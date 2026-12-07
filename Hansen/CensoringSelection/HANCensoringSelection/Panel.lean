/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Panel censored regression: Honoré's symmetry (Hansen, §27.12, pp. 866–867)

`Y*ₜ = Xₜ'β + u + eₜ`, `t = 1, 2`. Conditional on `(X₁, X₂, u)` the latent pair is
`(a₁ + e₁, a₂ + e₂)`, `aₜ = Xₜ'β + u`, so its law is the image of the law `ν` of `(e₁, e₂)` under
`p ↦ (a₁ + p₁, a₂ + p₂)`.

* `honore_symmetry`: if `(e₁, e₂)` is exchangeable (`ν` invariant under swapping the
  coordinates), the law of `(Y₁*, Y₂*)` is invariant under the reflection in the 45° line
  `y₂ − y₁ = ΔX'β`, `ΔX = X₂ − X₁`, and this line does not involve the fixed effect `u`.
* `honore_needs_exchangeable` (corrections): independence of `(e₁, e₂)` from `(X, u)` is not
  enough, as the text states; with non-exchangeable errors (`e₁ = 0`, `e₂ = 1`) the symmetry
  fails.
* `honore_point_printed`: the text places the line through `(ΔX'β, 0)`; with `ΔX = X₂ − X₁` the
  line `y₂ − y₁ = ΔX'β` passes through `(−ΔX'β, 0)`, and the reflection in the line through
  `(ΔX'β, 0)` is not a symmetry when `ΔX'β ≠ 0` (corrections).

The moment conditions, the GMM estimator and its distribution theory (Honoré 1992), the random
effects Tobit and Kyriazidou's panel selection estimator are cited in the text and not
formalised.
-/

namespace Hansen.CensoringSelection

open MeasureTheory

/-- The latent pair `(a₁ + e₁, a₂ + e₂)`. -/
def honoreShift (a₁ a₂ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (a₁ + p.1, a₂ + p.2)

/-- The reflection in the 45° line `y₂ = y₁ − c` (through `(c, 0)`):
`(y₁, y₂) ↦ (y₂ + c, y₁ − c)`. -/
def honoreRefl (c : ℝ) (y : ℝ × ℝ) : ℝ × ℝ := (y.2 + c, y.1 - c)

/-- The shift is measurable. -/
theorem honore_measurable_shift (a₁ a₂ : ℝ) : Measurable (honoreShift a₁ a₂) := by
  unfold honoreShift
  fun_prop

/-- The reflection is measurable. -/
theorem honore_measurable_refl (c : ℝ) : Measurable (honoreRefl c) := by
  unfold honoreRefl
  fun_prop

/-- **Hansen, §27.12**, p. 866 (Honoré 1992), with the exchangeability the text omits: if the law
`ν` of `(e₁, e₂)` is exchangeable, then given `(X₁, X₂, u)` the law of `(Y₁*, Y₂*)` is symmetric
about the 45° line `y₂ − y₁ = (X₂ − X₁)'β`, i.e. invariant under the reflection
`(y₁, y₂) ↦ (y₂ + c, y₁ − c)` with `c = (X₁ − X₂)'β`; the line does not depend on `u`. -/
theorem honore_symmetry {k : ℕ} (ν : Measure (ℝ × ℝ)) (hex : ν.map Prod.swap = ν)
    (x₁ x₂ β : Fin k → ℝ) (u : ℝ) :
    (ν.map (honoreShift (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u))).map (honoreRefl ((x₁ - x₂) ⬝ᵥ β)) =
      ν.map (honoreShift (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u)) := by
  rw [Measure.map_map (honore_measurable_refl _) (honore_measurable_shift _ _)]
  have hc : honoreRefl ((x₁ - x₂) ⬝ᵥ β) ∘ honoreShift (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u) =
      honoreShift (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u) ∘ Prod.swap := by
    funext p
    simp only [Function.comp_apply, honoreRefl, honoreShift, Prod.fst_swap, Prod.snd_swap,
      sub_dotProduct, Prod.mk.injEq]
    constructor <;> ring
  rw [hc, ← Measure.map_map (honore_measurable_shift _ _) measurable_swap, hex]

/-- **Hansen, §27.12**, p. 866: independence of the errors from `(X, u)` is not enough for
Honoré's symmetry; exchangeability of `(e₁, e₂)` is needed. With the (degenerate, independent)
errors `e₁ = 0`, `e₂ = 1` the law `δ_{(a₁, a₂ + 1)}` is not invariant under the reflection. -/
theorem honore_needs_exchangeable :
    ¬ ∀ (ν : Measure (ℝ × ℝ)) (a₁ a₂ : ℝ),
      (ν.map (honoreShift a₁ a₂)).map (honoreRefl (a₁ - a₂)) = ν.map (honoreShift a₁ a₂) := by
  intro h
  have := h (Measure.dirac (0, 1)) 0 0
  rw [Measure.map_dirac' (honore_measurable_shift 0 0),
    Measure.map_dirac' (honore_measurable_refl _)] at this
  have h2 := congrArg (fun μ : Measure (ℝ × ℝ) ↦ μ {((0 : ℝ), (1 : ℝ))}) this
  simp only [honoreShift, honoreRefl] at h2
  norm_num [Measure.dirac_apply_of_mem] at h2

/-- **Hansen, §27.12**, p. 866: the axis of symmetry. With `ΔX = X₂ − X₁` the line
`y₂ − y₁ = ΔX'β` passes through `(−ΔX'β, 0)`; the reflection in the 45° line through the printed
point `(ΔX'β, 0)` is not a symmetry when `ΔX'β ≠ 0`: for exchangeable errors `e = 0` the law is
`δ_{(a₁, a₂)}` and its reflection is a different point mass. -/
theorem honore_point_printed {k : ℕ} (x₁ x₂ β : Fin k → ℝ) (u : ℝ)
    (hΔ : (x₂ - x₁) ⬝ᵥ β ≠ 0) :
    (Measure.dirac ((0 : ℝ), (0 : ℝ))).map Prod.swap = Measure.dirac ((0 : ℝ), (0 : ℝ)) ∧
      ((Measure.dirac ((0 : ℝ), (0 : ℝ))).map (honoreShift (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u))).map
          (honoreRefl ((x₂ - x₁) ⬝ᵥ β)) ≠
        (Measure.dirac ((0 : ℝ), (0 : ℝ))).map (honoreShift (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u)) := by
  refine ⟨by rw [Measure.map_dirac' measurable_swap]; rfl, fun h ↦ hΔ ?_⟩
  rw [Measure.map_dirac' (honore_measurable_shift _ _),
    Measure.map_dirac' (honore_measurable_refl _)] at h
  have h2 := congrArg (fun μ : Measure (ℝ × ℝ) ↦
    μ {honoreShift (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u) ((0 : ℝ), (0 : ℝ))}) h
  simp only [Measure.dirac_apply_of_mem (Set.mem_singleton _)] at h2
  by_contra hne
  rw [Measure.dirac_apply' _ (measurableSet_singleton _)] at h2
  simp only [Set.indicator, Set.mem_singleton_iff, honoreRefl, honoreShift, Prod.mk.injEq] at h2
  split_ifs at h2 with hh
  · apply hne
    have := hh.1
    simp only [sub_dotProduct] at this ⊢
    linarith
  · exact zero_ne_one h2

end Hansen.CensoringSelection
