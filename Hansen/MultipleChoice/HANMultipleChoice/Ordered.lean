/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.BigOperators.Intervals
import HANBinaryChoice.Models

/-!
# Ordered response (Hansen, §26.10, pp. 844–845)

The latent model `U* = X'β + ε`, `ε ∼ G`, with thresholds `α_1 < ⋯ < α_{J−1}` and
`Y = j` iff `α_{j−1} < U* ≤ α_j` (`α_0 = −∞`, `α_J = +∞`).

* `ordCum`: the cumulative probabilities `P[Y ≤ j | x] = G(α_j − x'β)` (`0` for `j = 0`, `1` for
  `j = J`); `ordP`: `P_j(x) = G(α_j − x'β) − G(α_{j−1} − x'β)`.
* `ord_latent_first`, `ord_latent_mid`, `ord_latent_last`: the response probabilities from the
  latent model for an error law with distribution function `G`.
* `ord_sum` (the probabilities sum to one), `ord_nonneg`, `ord_cum` (partial sums are the
  cumulative probabilities).
* Marginal effects: `ord_me` (`∂P_j/∂x = β(g(α_{j−1} − x'β) − g(α_j − x'β))`) and `ord_me_cum`
  (`∂P[Y ≤ j | x]/∂x = −βg(α_j − x'β)`), in every direction.
* `ord_binary`: with `J = 2` the model is binary choice, `P_2(x) = 1 − G(α_1 − x'β)`, which is
  `G(x'β − α_1)` for symmetric `G`; `ord_binary_latent` derives it from the latent model with
  Hansen Ch 25's `latent_index` (the binary choice model with intercept `−α_1`).
-/

namespace Hansen.MultipleChoice

open MeasureTheory Finset
open scoped Matrix

/-- Hansen, p. 844: the cumulative response probability `P[Y ≤ j | X = x]` of the ordered
model with `J = m + 1` categories and index `u = x'β`: `0` for `j = 0`, `G(α_j − u)` for
`1 ≤ j ≤ m`, and `1` for `j > m`. -/
noncomputable def ordCum (G : ℝ → ℝ) (α : ℕ → ℝ) (m : ℕ) (u : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j ≤ m then G (α j - u) else 1

/-- Hansen, p. 844: the ordered response probability `P_j(x) = P[Y ≤ j] − P[Y ≤ j − 1]`. -/
noncomputable def ordP (G : ℝ → ℝ) (α : ℕ → ℝ) (m : ℕ) (u : ℝ) (j : ℕ) : ℝ :=
  ordCum G α m u j - ordCum G α m u (j - 1)

/-- Hansen, p. 844: for interior categories `2 ≤ j ≤ J − 1`,
`P_j(x) = G(α_j − x'β) − G(α_{j−1} − x'β)`. -/
theorem ord_interior (G : ℝ → ℝ) (α : ℕ → ℝ) {m j : ℕ} (u : ℝ) (h2 : 2 ≤ j) (hm : j ≤ m) :
    ordP G α m u j = G (α j - u) - G (α (j - 1) - u) := by
  unfold ordP ordCum
  simp only [show j ≠ 0 by omega, show j - 1 ≠ 0 by omega, hm, show j - 1 ≤ m by omega,
    ↓reduceIte]

/-- **Hansen, p. 844**: the latent model gives `P[Y = 1 | x] = P[x'β + ε ≤ α_1] = G(α_1 − x'β)`
for an error law `ν` with distribution function `G`. -/
theorem ord_latent_first (ν : Measure ℝ) [IsFiniteMeasure ν] (G : ℝ → ℝ)
    (hG : ∀ t, ν.real (Set.Iic t) = G t) (α : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    ν.real {e | u + e ≤ α 1} = ordP G α m u 1 := by
  unfold ordP ordCum
  simp only [one_ne_zero, hm, ↓reduceIte, Nat.sub_self, sub_zero]
  rw [← hG]
  congr 1
  ext e; simp only [Set.mem_ofPred_eq, Set.mem_Iic]; constructor <;> intro h <;> linarith

/-- **Hansen, p. 844**: `P[Y = j | x] = P[α_{j−1} < x'β + ε ≤ α_j]
= G(α_j − x'β) − G(α_{j−1} − x'β)` for interior `j`. -/
theorem ord_latent_mid (ν : Measure ℝ) [IsFiniteMeasure ν] (G : ℝ → ℝ)
    (hG : ∀ t, ν.real (Set.Iic t) = G t) (α : ℕ → ℝ) {m j : ℕ} (hα : α (j - 1) ≤ α j)
    (h2 : 2 ≤ j) (hm : j ≤ m) (u : ℝ) :
    ν.real {e | α (j - 1) < u + e ∧ u + e ≤ α j} = ordP G α m u j := by
  rw [ord_interior G α u h2 hm, ← hG, ← hG]
  have hset : {e | α (j - 1) < u + e ∧ u + e ≤ α j} =
      Set.Iic (α j - u) \ Set.Iic (α (j - 1) - u) := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_Iic, not_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [hset, measureReal_sdiff (Set.Iic_subset_Iic.2 (by linarith)) measurableSet_Iic]

/-- **Hansen, p. 844**: `P[Y = J | x] = P[α_{J−1} < x'β + ε] = 1 − G(α_{J−1} − x'β)` for a
probability law of the error. -/
theorem ord_latent_last (ν : Measure ℝ) [IsProbabilityMeasure ν] (G : ℝ → ℝ)
    (hG : ∀ t, ν.real (Set.Iic t) = G t) (α : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    ν.real {e | α m < u + e} = ordP G α m u (m + 1) := by
  unfold ordP ordCum
  simp only [Nat.add_sub_cancel, show m + 1 ≠ 0 by omega, show ¬ m + 1 ≤ m by omega,
    show m ≠ 0 by omega, le_refl, ↓reduceIte]
  rw [← hG, ← probReal_compl_eq_one_sub measurableSet_Iic]
  congr 1
  ext e; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Iic, not_le]
  constructor <;> intro h <;> linarith

/-- Hansen, p. 844: the ordered response probabilities sum to one,
`Σ_{j=1}^{J} P_j(x) = 1`. -/
theorem ord_sum (G : ℝ → ℝ) (α : ℕ → ℝ) (m : ℕ) (u : ℝ) :
    ∑ i ∈ range (m + 1), ordP G α m u (i + 1) = 1 := by
  unfold ordP
  simp only [Nat.add_sub_cancel]
  rw [sum_range_sub (fun i => ordCum G α m u i)]
  unfold ordCum
  simp

/-- Hansen, p. 844: the cumulative probabilities are partial sums,
`P[Y ≤ j | x] = Σ_{i ≤ j} P_i(x)`. -/
theorem ord_cum (G : ℝ → ℝ) (α : ℕ → ℝ) (m : ℕ) (u : ℝ) (j : ℕ) :
    ∑ i ∈ range j, ordP G α m u (i + 1) = ordCum G α m u j := by
  unfold ordP
  simp only [Nat.add_sub_cancel]
  rw [sum_range_sub (fun i => ordCum G α m u i)]
  unfold ordCum
  simp

/-- Hansen, p. 844: with a nondecreasing `G` valued in `[0, 1]` and ordered thresholds the
response probabilities are nonnegative. -/
theorem ord_nonneg {G : ℝ → ℝ} (hG : Monotone G) (h0 : ∀ t, 0 ≤ G t) (h1 : ∀ t, G t ≤ 1)
    {α : ℕ → ℝ} (hα : Monotone α) (m : ℕ) (u : ℝ) (j : ℕ) : 0 ≤ ordP G α m u j := by
  unfold ordP ordCum
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  by_cases hj1 : j - 1 = 0
  · have : j = 1 := by omega
    subst this
    by_cases hm : 1 ≤ m <;> simp [hm, h0]
  · by_cases hm : j ≤ m
    · simp only [show j ≠ 0 by omega, hj1, hm, show j - 1 ≤ m by omega, ↓reduceIte, sub_nonneg]
      exact hG (by linarith [hα (Nat.sub_le j 1)])
    · by_cases hm' : j - 1 ≤ m
      · simp only [show j ≠ 0 by omega, hj1, hm, hm', ↓reduceIte, sub_nonneg]
        exact h1 _
      · simp [show j ≠ 0 by omega, hj1, hm, hm']

/-- **Hansen, p. 844**: the marginal effect of an interior category,
`∂P_j(x)/∂x = β(g(α_{j−1} − x'β) − g(α_j − x'β))`, in every direction `h`. -/
theorem ord_me {k : ℕ} {G g : ℝ → ℝ} (hG : ∀ t, HasDerivAt G (g t) t) (α : ℕ → ℝ)
    {m j : ℕ} (h2 : 2 ≤ j) (hm : j ≤ m) (β x h : Fin k → ℝ) :
    HasDerivAt (fun t : ℝ => ordP G α m ((x + t • h) ⬝ᵥ β) j)
      ((g (α (j - 1) - x ⬝ᵥ β) - g (α j - x ⬝ᵥ β)) * (h ⬝ᵥ β)) 0 := by
  have hu : ∀ c : ℝ, HasDerivAt (fun t : ℝ => c - (x + t • h) ⬝ᵥ β) (-(h ⬝ᵥ β)) 0 := by
    intro c
    have : (fun t : ℝ => c - (x + t • h) ⬝ᵥ β) = fun t => (c - x ⬝ᵥ β) - t * (h ⬝ᵥ β) := by
      funext t; rw [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    rw [this]
    exact (((hasDerivAt_id (0 : ℝ)).mul_const (h ⬝ᵥ β)).const_sub (c - x ⬝ᵥ β)).congr_deriv
      (by ring)
  have hA := HasDerivAt.comp_of_eq (0 : ℝ) (hG (α j - x ⬝ᵥ β)) (hu (α j)) (by simp)
  have hB := HasDerivAt.comp_of_eq (0 : ℝ) (hG (α (j - 1) - x ⬝ᵥ β)) (hu (α (j - 1))) (by simp)
  have hfun : (fun t : ℝ => ordP G α m ((x + t • h) ⬝ᵥ β) j) =
      fun t => G (α j - (x + t • h) ⬝ᵥ β) - G (α (j - 1) - (x + t • h) ⬝ᵥ β) := by
    funext t; exact ord_interior G α _ h2 hm
  rw [hfun]
  refine (hA.sub hB).congr_deriv ?_
  ring

/-- **Hansen, p. 844**: the marginal cumulative effect
`∂P[Y ≤ j | x]/∂x = −βg(α_j − x'β)` (`1 ≤ j ≤ J − 1`), in every direction `h`. -/
theorem ord_me_cum {k : ℕ} {G g : ℝ → ℝ} (hG : ∀ t, HasDerivAt G (g t) t) (α : ℕ → ℝ)
    {m j : ℕ} (h1 : 1 ≤ j) (hm : j ≤ m) (β x h : Fin k → ℝ) :
    HasDerivAt (fun t : ℝ => ordCum G α m ((x + t • h) ⬝ᵥ β) j)
      (-(g (α j - x ⬝ᵥ β) * (h ⬝ᵥ β))) 0 := by
  have hu : HasDerivAt (fun t : ℝ => α j - (x + t • h) ⬝ᵥ β) (-(h ⬝ᵥ β)) 0 := by
    have : (fun t : ℝ => α j - (x + t • h) ⬝ᵥ β) =
        fun t => (α j - x ⬝ᵥ β) - t * (h ⬝ᵥ β) := by
      funext t; rw [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    rw [this]
    exact (((hasDerivAt_id (0 : ℝ)).mul_const (h ⬝ᵥ β)).const_sub (α j - x ⬝ᵥ β)).congr_deriv
      (by ring)
  have hA := HasDerivAt.comp_of_eq (0 : ℝ) (hG (α j - x ⬝ᵥ β)) hu (by simp)
  have hfun : (fun t : ℝ => ordCum G α m ((x + t • h) ⬝ᵥ β) j) =
      fun t => G (α j - (x + t • h) ⬝ᵥ β) := by
    funext t; unfold ordCum; simp [show j ≠ 0 by omega, hm]
  rw [hfun]
  refine hA.congr_deriv ?_
  ring

/-- **Hansen, p. 844**: when `J = 2` the ordered model is binary choice:
`P_2(x) = 1 − G(α_1 − x'β)`, which equals `G(x'β − α_1)` when `G(−t) = 1 − G(t)`. -/
theorem ord_binary {G : ℝ → ℝ} (hsym : ∀ t, G (-t) = 1 - G t) (α : ℕ → ℝ) (u : ℝ) :
    ordP G α 1 u 2 = 1 - G (α 1 - u) ∧ ordP G α 1 u 2 = G (u - α 1) := by
  have h : ordP G α 1 u 2 = 1 - G (α 1 - u) := by
    unfold ordP ordCum; norm_num
  refine ⟨h, ?_⟩
  rw [h, ← hsym, neg_sub]

/-- **Hansen, p. 844**: with `J = 2` the latent ordered model is the binary choice latent model
(25.3) of Ch 25 with index `x'β − α_1`: `P[Y = 2 | x] = P[x'β + ε > α_1] = 1 − G(α_1 − x'β)`
(Hansen Ch 25's `latent_index`). -/
theorem ord_binary_latent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : Ω → ℝ} (he : Measurable e) {G : ℝ → ℝ}
    (hG : ∀ t, P.real {ω | e ω ≤ t} = G t) (α : ℕ → ℝ) (u : ℝ) :
    P.real {ω | α 1 < u + e ω} = ordP G α 1 u 2 := by
  have h := Hansen.BinaryChoice.latent_index he hG (u - α 1)
  have hs : {ω | α 1 < u + e ω} = {ω | 0 < (u - α 1) + e ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have h2 : ordP G α 1 u 2 = 1 - G (α 1 - u) := by unfold ordP ordCum; norm_num
  rw [hs, h, h2, neg_sub]

end Hansen.MultipleChoice
