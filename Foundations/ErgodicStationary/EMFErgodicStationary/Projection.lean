/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.LinearProcess
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Projection on the infinite past (Hansen §§14.14–14.15, pp. 460–461)

In a real Hilbert space, `pastSpan V t` is the closed linear span of `{V_s : s < t}` and
`projErr V t = V_t − P_{t−1}[V_t]` is the error of the orthogonal projection of `V_t` onto it
(Hansen's projection theorem for Hilbert spaces, cited to Brockwell–Davis Theorem 2.3.1, is
Mathlib's `Submodule.starProjection`). The errors are orthogonal to the past (`proj_err_orth`),
mutually orthogonal (`proj_err_uncorr`), no longer than `V_t` (`proj_err_norm_le`) and
orthogonal to any vector orthogonal to all `V_s` (`proj_err_orth_of`).

Hansen, **Theorem 14.16** (p. 461) for a covariance-stationary `Y_t` (`theorem_14_16`), with
`V_t` the centred `L²` class of `Y_t`: `Y_t = μ + P_{t−1}[Y_t] + e_t`, `E e_t = 0`,
`E(e_{t−j}e_t) = 0` for `j ≥ 1`, and `E e_t² ≤ var Y_t ≤ E Y_t² < ∞`. Hansen projects on
`(1, Ỹ_{t−1})`; projecting the centred variable on the centred past is the same projection.

Not formalised (recorded in `docs/source-map.md`): that `σ² = E e_t²` does not depend on `t`
(it needs the unitary shift of the closed span), the strict stationarity of `e_t` for strictly
stationary `Y_t` (it needs a measurable version of the projection), and the Wold decomposition
(Hansen **Theorems 14.17–14.18**, which Hansen only sketches and cites to Brockwell–Davis
Theorem 5.7.1).
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Hansen, §14.14, p. 460: the closed linear span of the infinite past `{V_s : s < t}`. -/
noncomputable def pastSpan (V : ℤ → E) (t : ℤ) : Submodule ℝ E :=
  (Submodule.span ℝ (V '' Set.Iio t)).topologicalClosure

/-- The closed span of the past is complete. -/
theorem proj_complete [CompleteSpace E] (V : ℤ → E) (t : ℤ) : CompleteSpace (pastSpan V t) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Hansen, (14.18), p. 460: the projection error `e_t = V_t − P_{t−1}[V_t]`. -/
noncomputable def projErr [CompleteSpace E] (V : ℤ → E) (t : ℤ) : E :=
  letI := proj_complete V t
  V t - (pastSpan V t).starProjection (V t)

/-- The past spans increase with `t`. -/
theorem proj_pastSpan_mono (V : ℤ → E) {s t : ℤ} (h : s ≤ t) : pastSpan V s ≤ pastSpan V t :=
  Submodule.topologicalClosure_mono (Submodule.span_mono (Set.image_mono fun _ hr =>
    lt_of_lt_of_le hr h))

/-- `V_s` lies in the past span at `t` for `s < t`. -/
theorem proj_mem_pastSpan (V : ℤ → E) {s t : ℤ} (h : s < t) : V s ∈ pastSpan V t :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨s, h, rfl⟩)

/-- The projection error is orthogonal to the past. -/
theorem proj_err_orth [CompleteSpace E] (V : ℤ → E) (t : ℤ) {w : E} (hw : w ∈ pastSpan V t) :
    inner ℝ (projErr V t) w = 0 := by
  have := proj_complete V t
  exact Submodule.starProjection_inner_eq_zero (V t) w hw

/-- The projection error at `t − j` lies in the past span at `t` for `j ≥ 1`. -/
theorem proj_err_mem [CompleteSpace E] (V : ℤ → E) {s t : ℤ} (h : s < t) :
    projErr V s ∈ pastSpan V t := by
  have := proj_complete V s
  refine Submodule.sub_mem _ (proj_mem_pastSpan V h) ?_
  exact proj_pastSpan_mono V h.le (Submodule.starProjection_apply_mem _ _)

/-- Hansen, Theorem 14.16 (p. 461), in a Hilbert space: projection errors at different dates
are orthogonal (`E(e_{t−j}e_t) = 0`, `j ≥ 1`). -/
theorem proj_err_uncorr [CompleteSpace E] (V : ℤ → E) {s t : ℤ} (h : s < t) :
    inner ℝ (projErr V s) (projErr V t) = 0 := by
  rw [real_inner_comm]
  exact proj_err_orth V t (proj_err_mem V h)

/-- Hansen, (14.19), p. 461: `‖e_t‖ ≤ ‖V_t‖` (`σ² = E e_t² ≤ E Y_t²`). -/
theorem proj_err_norm_le [CompleteSpace E] (V : ℤ → E) (t : ℤ) : ‖projErr V t‖ ≤ ‖V t‖ := by
  have := proj_complete V t
  have horth : inner ℝ ((pastSpan V t).starProjection (V t)) (projErr V t) = 0 := by
    rw [real_inner_comm]
    exact proj_err_orth V t (Submodule.starProjection_apply_mem _ _)
  have hsum : (pastSpan V t).starProjection (V t) + projErr V t = V t := by
    simp [projErr]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [hsum] at h
  nlinarith [norm_nonneg (projErr V t), norm_nonneg (V t),
    mul_self_nonneg ‖(pastSpan V t).starProjection (V t)‖]

/-- If `u` is orthogonal to every `V_s`, it is orthogonal to the projection errors. -/
theorem proj_err_orth_of [CompleteSpace E] (V : ℤ → E) {u : E}
    (hu : ∀ s, inner ℝ (V s) u = 0) (t : ℤ) : inner ℝ (projErr V t) u = 0 := by
  have := proj_complete V t
  have hle : pastSpan V t ≤ (ℝ ∙ u)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
    rw [Submodule.span_le]
    rintro _ ⟨s, -, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact hu s
  have h1 := (Submodule.mem_orthogonal_singleton_iff_inner_left).1
    (hle (Submodule.starProjection_apply_mem (pastSpan V t) (V t)))
  rw [projErr, inner_sub_left, hu t, h1, sub_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hansen, **Theorem 14.16** (p. 461): for a covariance-stationary `Y_t`, with
`P_{t−1}[Y_t]` the projection on the closed span of the past and `e_t = Y_t − μ − P_{t−1}[Y_t]`
(in `L²`): `Y_t = μ + P_{t−1}[Y_t] + e_t`, `E e_t = 0`, `E(e_{t−j}e_t) = 0` for `j ≥ 1`, and
`E e_t² ≤ var(Y_t) ≤ E Y_t² < ∞`. -/
theorem theorem_14_16 {Y : ℤ → Ω → ℝ} (h : IsCovStationary P Y) (t : ℤ) :
    (∀ᵐ ω ∂P, Y t ω = ∫ ω, Y 0 ω ∂P +
        (centLift P Y h.1 t - projErr (centLift P Y h.1) t : Lp ℝ 2 P) ω +
        projErr (centLift P Y h.1) t ω) ∧
      ∫ ω, projErr (centLift P Y h.1) t ω ∂P = 0 ∧
      (∀ j : ℕ, 1 ≤ j → ∫ ω, projErr (centLift P Y h.1) (t - j) ω *
        projErr (centLift P Y h.1) t ω ∂P = 0) ∧
      ∫ ω, projErr (centLift P Y h.1) t ω ^ 2 ∂P ≤ autocov P Y 0 ∧
      autocov P Y 0 ≤ ∫ ω, Y t ω ^ 2 ∂P := by
  set V := centLift P Y h.1 with hV
  refine ⟨?_, ?_, fun j hj => ?_, ?_, ?_⟩
  · filter_upwards [linproc_centLift_ae h.1 t, Lp.coeFn_sub (V t) (projErr V t)] with ω h1 h2
    rw [h2, Pi.sub_apply]
    have h1' : V t ω = Y t ω - ∫ ω, Y 0 ω ∂P := h1
    rw [h1']
    ring
  · rw [linproc_integral_eq_inner_one]
    exact proj_err_orth_of V (fun s => linproc_centLift_inner_one h s) t
  · rw [← linproc_inner_eq_integral]
    exact proj_err_uncorr V (by omega)
  · rw [← linproc_norm_sq_eq_integral]
    have h1 := proj_err_norm_le V t
    have h2 : ‖V t‖ ^ 2 = autocov P Y 0 := by
      rw [← real_inner_self_eq_norm_sq, hV, linproc_gram h, sub_self]
    rw [← h2]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  · have h2 : autocov P Y 0 = Var[Y t; P] := by
      rw [autocov, ← h.2.2 t 0, add_zero,
        covariance_self ((h.1 t).aestronglyMeasurable.aemeasurable)]
    rw [h2]
    exact variance_le_expectation_sq (h.1 t).aestronglyMeasurable

end Econometrics.ErgodicStationary
