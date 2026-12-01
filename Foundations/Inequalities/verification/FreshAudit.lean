import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.Jensen
import EMFMatrixAlgebra.Norms
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Instances.Matrix
import EMFMatrixAlgebra.MoorePenrose
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Independence.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Inequalities for real numbers

Hansen (2022), Appendix B.1, pp. 979–980, with the proofs of §B.5, p. 985.

* The triangle inequality `|∑ xⱼ| ≤ ∑ |xⱼ|` (`eq_B_1`), with the book's two-term step
  (`realnum_abs_add_le`).
* Jensen's inequality for finite weighted means, convex and concave (`eq_B_2`,
  `eq_B_2_concave`), and its equal-weight form (`eq_B_3`, `eq_B_3_concave`).
* The weighted geometric–arithmetic mean inequality (`eq_B_4`).
* Norm monotonicity `(∑ |xⱼ|^s)^{1/s} ≤ (∑ |xⱼ|^t)^{1/t}` for `0 < t ≤ s` (`eq_B_8`), proved
  by normalising to `∑ |yⱼ|^t = 1`; the book defers the proof to *Probability and Statistics
  for Economists*.
* Loève's `c_r` inequalities: `|∑ xⱼ|^r ≤ ∑ |xⱼ|^r` for `0 < r ≤ 1` (`eq_B_5`, from (B.8)),
  `|∑ xⱼ|^r ≤ m^{r-1} ∑ |xⱼ|^r` for `r ≥ 1` (`eq_B_6`), and the two-term form with
  `C_r = max(1, 2^{r-1})` (`eq_B_7`).
-/

namespace Econometrics.Inequalities

open Finset

/-- Hansen, proof of (B.1), p. 985: the case `m = 2`, from `-|xⱼ| ≤ xⱼ ≤ |xⱼ|`. -/
theorem realnum_abs_add_le (x₁ x₂ : ℝ) : |x₁ + x₂| ≤ |x₁| + |x₂| := by
  rw [abs_le]
  constructor <;> linarith [neg_abs_le x₁, le_abs_self x₁, neg_abs_le x₂, le_abs_self x₂]

/-- Hansen, (B.1), p. 979, **triangle inequality**: `|∑ⱼ xⱼ| ≤ ∑ⱼ |xⱼ|` (the book applies the
two-term case `m - 1` times; here by induction over the index set). -/
theorem eq_B_1 {ι : Type*} (s : Finset ι) (x : ι → ℝ) : |∑ j ∈ s, x j| ≤ ∑ j ∈ s, |x j| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (realnum_abs_add_le _ _).trans (add_le_add le_rfl ih)

/-- Hansen, (B.2), p. 979, **Jensen's inequality**: for convex `g : ℝ → ℝ`, nonnegative weights
summing to one and any reals, `g(∑ aⱼxⱼ) ≤ ∑ aⱼ g(xⱼ)`. -/
theorem eq_B_2 {ι : Type*} (s : Finset ι) {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (a x : ι → ℝ) (ha : ∀ j ∈ s, 0 ≤ a j) (ha1 : ∑ j ∈ s, a j = 1) :
    g (∑ j ∈ s, a j * x j) ≤ ∑ j ∈ s, a j * g (x j) := by
  simpa [smul_eq_mul] using hg.map_sum_le ha ha1 (fun j _ => Set.mem_univ (x j))

/-- Hansen, (B.2), p. 979: for concave `g` the inequality is reversed. -/
theorem eq_B_2_concave {ι : Type*} (s : Finset ι) {g : ℝ → ℝ} (hg : ConcaveOn ℝ Set.univ g)
    (a x : ι → ℝ) (ha : ∀ j ∈ s, 0 ≤ a j) (ha1 : ∑ j ∈ s, a j = 1) :
    ∑ j ∈ s, a j * g (x j) ≤ g (∑ j ∈ s, a j * x j) := by
  simpa [smul_eq_mul] using hg.le_map_sum ha ha1 (fun j _ => Set.mem_univ (x j))

/-- Hansen, (B.3), p. 979: Jensen's inequality with equal weights `aⱼ = 1/m`,
`g(m⁻¹ ∑ xⱼ) ≤ m⁻¹ ∑ g(xⱼ)`. -/
theorem eq_B_3 {m : ℕ} (hm : 0 < m) {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (x : Fin m → ℝ) :
    g ((m : ℝ)⁻¹ * ∑ j, x j) ≤ (m : ℝ)⁻¹ * ∑ j, g (x j) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h := eq_B_2 univ hg (fun _ => (m : ℝ)⁻¹) x (fun _ _ => by positivity)
    (by simp [hm'])
  simpa [mul_sum] using h

/-- Hansen, (B.3), p. 979: the equal-weight form for concave `g`. -/
theorem eq_B_3_concave {m : ℕ} (hm : 0 < m) {g : ℝ → ℝ} (hg : ConcaveOn ℝ Set.univ g)
    (x : Fin m → ℝ) : (m : ℝ)⁻¹ * ∑ j, g (x j) ≤ g ((m : ℝ)⁻¹ * ∑ j, x j) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h := eq_B_2_concave univ hg (fun _ => (m : ℝ)⁻¹) x (fun _ _ => by positivity)
    (by simp [hm'])
  simpa [mul_sum] using h

/-- Hansen, (B.4), p. 979, **geometric mean inequality**: for nonnegative weights summing to one
and nonnegative `xⱼ`, `∏ xⱼ^{aⱼ} ≤ ∑ aⱼ xⱼ`. -/
theorem eq_B_4 {ι : Type*} (s : Finset ι) (a x : ι → ℝ) (ha : ∀ j ∈ s, 0 ≤ a j)
    (ha1 : ∑ j ∈ s, a j = 1) (hx : ∀ j ∈ s, 0 ≤ x j) :
    ∏ j ∈ s, x j ^ a j ≤ ∑ j ∈ s, a j * x j :=
  Real.geom_mean_le_arith_mean_weighted s a x ha ha1 hx

/-- Norm monotonicity, normalised form: if `∑ |yⱼ|^t = 1` and `0 < t ≤ s` then
`∑ |yⱼ|^s ≤ 1`. -/
theorem realnum_sum_rpow_le_one {ι : Type*} (S : Finset ι) (y : ι → ℝ) {t s : ℝ} (ht : 0 < t)
    (hts : t ≤ s) (h1 : ∑ j ∈ S, |y j| ^ t = 1) : ∑ j ∈ S, |y j| ^ s ≤ 1 := by
  rw [← h1]
  refine sum_le_sum fun j hj => ?_
  have hle : |y j| ^ t ≤ 1 := by
    rw [← h1]
    exact single_le_sum (f := fun j => |y j| ^ t) (fun i _ => by positivity) hj
  have hy1 : |y j| ≤ 1 := by
    by_contra hcon
    have := Real.one_lt_rpow (not_le.mp hcon) ht
    linarith
  exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hy1 ht.le hts

/-- Hansen, (B.8), p. 980, **norm monotonicity**: for `0 < t ≤ s` and any reals,
`(∑ |xⱼ|^s)^{1/s} ≤ (∑ |xⱼ|^t)^{1/t}`. (The book's proof is deferred to *Probability and
Statistics for Economists*, Theorem 2.15; here: normalise so that `∑ |yⱼ|^t = 1`.) -/
theorem eq_B_8 {ι : Type*} (S : Finset ι) (x : ι → ℝ) {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    (∑ j ∈ S, |x j| ^ s) ^ (1 / s) ≤ (∑ j ∈ S, |x j| ^ t) ^ (1 / t) := by
  have hs : 0 < s := ht.trans_le hts
  set N := (∑ j ∈ S, |x j| ^ t) ^ (1 / t) with hN
  have hT0 : 0 ≤ ∑ j ∈ S, |x j| ^ t := sum_nonneg fun j _ => by positivity
  rcases hT0.eq_or_lt with hT | hT
  · -- all `xⱼ = 0`
    have hx : ∀ j ∈ S, x j = 0 := by
      intro j hj
      have h0 := (sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 hT.symm j hj
      have := (Real.rpow_eq_zero (abs_nonneg _) ht.ne').1 h0
      exact abs_eq_zero.1 this
    have hS : ∑ j ∈ S, |x j| ^ s = 0 :=
      sum_eq_zero fun j hj => by rw [hx j hj, abs_zero, Real.zero_rpow hs.ne']
    rw [hS, Real.zero_rpow (by positivity)]
    positivity
  · have hNpos : 0 < N := Real.rpow_pos_of_pos hT _
    have hNt : N ^ t = ∑ j ∈ S, |x j| ^ t := by
      rw [hN, ← Real.rpow_mul hT.le, one_div_mul_cancel ht.ne', Real.rpow_one]
    set y : ι → ℝ := fun j => x j / N with hy
    have hya : ∀ j, |y j| = |x j| / N := fun j => by
      rw [hy, abs_div, abs_of_pos hNpos]
    have hyp : ∀ p : ℝ, ∀ j, |y j| ^ p = |x j| ^ p / N ^ p := fun p j => by
      rw [hya, Real.div_rpow (abs_nonneg _) hNpos.le]
    have h1 : ∑ j ∈ S, |y j| ^ t = 1 := by
      simp_rw [hyp t, ← sum_div, hNt]
      exact div_self hT.ne'
    have h2 := realnum_sum_rpow_le_one S y ht hts h1
    simp_rw [hyp s, ← sum_div] at h2
    have hNs : 0 < N ^ s := Real.rpow_pos_of_pos hNpos s
    rw [div_le_one hNs] at h2
    calc (∑ j ∈ S, |x j| ^ s) ^ (1 / s) ≤ (N ^ s) ^ (1 / s) :=
          Real.rpow_le_rpow (sum_nonneg fun j _ => by positivity) h2 (by positivity)
      _ = N := by rw [← Real.rpow_mul hNpos.le, mul_one_div_cancel hs.ne', Real.rpow_one]

/-- Hansen, (B.5), p. 979, **Loève's `c_r` inequality** for `0 < r ≤ 1`:
`|∑ xⱼ|^r ≤ ∑ |xⱼ|^r`. (Proof: the triangle inequality and (B.8) with `s = 1`, `t = r`.) -/
theorem eq_B_5 {ι : Type*} (S : Finset ι) (x : ι → ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    |∑ j ∈ S, x j| ^ r ≤ ∑ j ∈ S, |x j| ^ r := by
  have h8 := eq_B_8 S x hr hr1
  simp only [Real.rpow_one, div_one] at h8
  have hsum : 0 ≤ ∑ j ∈ S, |x j| ^ r := sum_nonneg fun j _ => by positivity
  calc |∑ j ∈ S, x j| ^ r ≤ (∑ j ∈ S, |x j|) ^ r :=
        Real.rpow_le_rpow (abs_nonneg _) (eq_B_1 S x) hr.le
    _ ≤ ((∑ j ∈ S, |x j| ^ r) ^ (1 / r)) ^ r :=
        Real.rpow_le_rpow (sum_nonneg fun j _ => abs_nonneg _) h8 hr.le
    _ = ∑ j ∈ S, |x j| ^ r := by
        rw [← Real.rpow_mul hsum, one_div_mul_cancel hr.ne', Real.rpow_one]

/-- Hansen, (B.6), p. 979, **Loève's `c_r` inequality** for `r ≥ 1`:
`|∑_{j=1}^m xⱼ|^r ≤ m^{r-1} ∑ |xⱼ|^r`. -/
theorem eq_B_6 {ι : Type*} (S : Finset ι) (x : ι → ℝ) {r : ℝ} (hr : 1 ≤ r) :
    |∑ j ∈ S, x j| ^ r ≤ (S.card : ℝ) ^ (r - 1) * ∑ j ∈ S, |x j| ^ r :=
  (Real.rpow_le_rpow (abs_nonneg _) (eq_B_1 S x) (by linarith)).trans
    (Real.rpow_sum_le_const_mul_sum_rpow S x hr)

/-- Hansen, (B.7), p. 980: for `m = 2` and `r > 0`, `|a + b|^r ≤ C_r (|a|^r + |b|^r)` with
`C_r = max(1, 2^{r-1})`. -/
theorem eq_B_7 (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    |a + b| ^ r ≤ max 1 ((2 : ℝ) ^ (r - 1)) * (|a| ^ r + |b| ^ r) := by
  have hnn : 0 ≤ |a| ^ r + |b| ^ r := by positivity
  rcases le_total r 1 with h1 | h1
  · have h := eq_B_5 {0, 1} ![a, b] hr h1
    simp at h
    exact h.trans (le_mul_of_one_le_left hnn (le_max_left _ _))
  · have h := eq_B_6 {0, 1} ![a, b] h1
    norm_num at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)

end Econometrics.Inequalities

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Inequalities for vectors

Hansen (2022), Appendix B.2, p. 980, with the proofs of §B.5, pp. 985–986.

Vectors are `a : ι → ℝ` over a finite index type; `‖a‖` is the Euclidean norm `vnorm` of F1
(`Econometrics.MatrixAlgebra.vnorm`), and `‖a‖_p = (∑ |aⱼ|^p)^{1/p}` is `vectorsPNorm p a`.

* `‖a‖ ≤ ∑ |aⱼ|` (`eq_B_9`, by `c_r` with `r = 1/2` as in the book).
* The `c₂` inequality `(a + b)'(a + b) ≤ 2a'a + 2b'b` (`eq_B_10`).
* Hölder `|a'b| ≤ ‖a‖_p ‖b‖_q` (`eq_B_11`), Schwarz `|a'b| ≤ ‖a‖‖b‖` (`eq_B_12`), Minkowski
  `‖a + b‖_p ≤ ‖a‖_p + ‖b‖_p` (`eq_B_13`), and the triangle inequality (`eq_B_14`, from (B.13)
  with `p = 2`).
-/

namespace Econometrics.Inequalities

open Finset Econometrics.MatrixAlgebra

variable {ι : Type*} [Fintype ι]

/-- Hansen, §B.2, p. 980: the `p`-norm `‖a‖_p = (∑ⱼ |aⱼ|^p)^{1/p}`. -/
noncomputable def vectorsPNorm (p : ℝ) (a : ι → ℝ) : ℝ := (∑ j, |a j| ^ p) ^ (1 / p)

/-- The Euclidean norm is the `2`-norm. -/
theorem vectors_vnorm_eq_pnorm (a : ι → ℝ) : vnorm a = vectorsPNorm 2 a := by
  rw [vnorm, vectorsPNorm, Real.sqrt_eq_rpow]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Real.rpow_two, sq_abs, sq]

/-- Hansen, (B.9), p. 980, **triangle inequality**: `‖a‖ ≤ ∑ⱼ |aⱼ|` (proof: (B.5) with
`r = 1/2`). -/
theorem eq_B_9 (a : ι → ℝ) : vnorm a ≤ ∑ j, |a j| := by
  have h := eq_B_5 univ (fun j => a j ^ 2) (r := 1 / 2) (by norm_num) (by norm_num)
  have hsum : 0 ≤ ∑ j, a j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  rw [abs_of_nonneg hsum] at h
  calc vnorm a = (∑ j, a j ^ 2) ^ (1 / 2 : ℝ) := by
        rw [vnorm, Real.sqrt_eq_rpow]
        simp [dotProduct, sq]
    _ ≤ ∑ j, |a j ^ 2| ^ (1 / 2 : ℝ) := h
    _ = ∑ j, |a j| := by
        refine sum_congr rfl fun j _ => ?_
        rw [abs_of_nonneg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]

/-- Hansen, (B.10), p. 980, the **`c₂` inequality**: `(a + b)'(a + b) ≤ 2a'a + 2b'b`. -/
theorem eq_B_10 (a b : ι → ℝ) :
    (a + b) ⬝ᵥ (a + b) ≤ 2 * (a ⬝ᵥ a) + 2 * (b ⬝ᵥ b) := by
  simp only [dotProduct, Pi.add_apply, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  nlinarith [sq_nonneg (a j - b j)]

/-- Hansen, (B.11), p. 980, **Hölder's inequality**: for conjugate `p, q > 1`,
`|a'b| ≤ ‖a‖_p ‖b‖_q`. -/
theorem eq_B_11 (a b : ι → ℝ) {p q : ℝ} (hpq : p.HolderConjugate q) :
    |a ⬝ᵥ b| ≤ vectorsPNorm p a * vectorsPNorm q b := by
  have h := Real.inner_le_Lp_mul_Lq univ (fun j => |a j|) (fun j => |b j|) hpq
  simp only [abs_abs] at h
  calc |a ⬝ᵥ b| ≤ ∑ j, |a j * b j| := eq_B_1 univ _
    _ = ∑ j, |a j| * |b j| := by simp [abs_mul]
    _ ≤ _ := h

/-- Hansen, (B.12), p. 980, **Schwarz inequality**: `|a'b| ≤ ‖a‖ ‖b‖`. -/
theorem eq_B_12 (a b : ι → ℝ) : |a ⬝ᵥ b| ≤ vnorm a * vnorm b := by
  rw [vectors_vnorm_eq_pnorm, vectors_vnorm_eq_pnorm]
  exact eq_B_11 a b Real.HolderConjugate.two_two

/-- Hansen, (B.13), p. 980, **Minkowski's inequality**: for `p ≥ 1`,
`‖a + b‖_p ≤ ‖a‖_p + ‖b‖_p`. -/
theorem eq_B_13 (a b : ι → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    vectorsPNorm p (a + b) ≤ vectorsPNorm p a + vectorsPNorm p b :=
  Real.Lp_add_le univ a b hp

/-- Hansen, (B.14), p. 980, **triangle inequality**: `‖a + b‖ ≤ ‖a‖ + ‖b‖` ((B.13) with
`p = 2`). -/
theorem eq_B_14 (a b : ι → ℝ) : vnorm (a + b) ≤ vnorm a + vnorm b := by
  simp only [vectors_vnorm_eq_pnorm]
  exact eq_B_13 a b one_le_two

end Econometrics.Inequalities

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Inequalities for matrices

Hansen (2022), Appendix B.3, p. 981, with the proofs of §B.5, pp. 986–988.

The Frobenius norm `‖A‖_F` is F1's `fnorm` and the spectral norm `‖A‖` is F1's `snorm`
(`Econometrics.MatrixAlgebra`).

* The Schwarz matrix inequality `‖AB‖ ≤ ‖A‖‖B‖` in both norms (`eq_B_15_frobenius`,
  `eq_B_15_spectral`), for any conformable `m × k` and `k × p` matrices (the book states it for
  `m × k` and `k × m`; the proof is general).
* The triangle inequality in both norms (`eq_B_16_frobenius`, `eq_B_16_spectral`).
* The trace inequality `tr(AB) ≤ ‖A‖ tr(B)` for symmetric `A` and `B ≥ 0` (`eq_B_17`), by the
  spectral decomposition as in the book; the quadratic inequality `b'Ab ≤ ‖A‖ b'b` (`eq_B_18`,
  from (B.17) with `B = bb'`).
* The strong Schwarz inequality `‖AB‖_F ≤ ‖A‖ ‖B‖_F` (`eq_B_19`), by the book's trace route.
* Norm equivalence `‖A‖ ≤ ‖A‖_F ≤ √r ‖A‖` (`eq_B_20`), F1's (A.18)–(A.19).
* The eigenvalue product inequality (`eq_B_21`): for symmetric `A, B ≥ 0`, every eigenvalue of
  `AB` is real and lies in `[λ_min(A)λ_min(B), λ_max(A)λ_max(B)]`. The book cites Zhang and
  Zhang (2006); the proof here writes a complex eigenpair `(a + ib, x + iy)` of `AB` in real
  form, shows `b · (x'Bx + y'By) = 0` and `a · (x'Bx + y'By) = u'Au + w'Aw` with `u = Bx`,
  `w = By`, and bounds both sides by Rayleigh quotients (`matrices_eigen_real_form`); the
  complex-eigenvector statement is `eq_B_21`.
-/

namespace Econometrics.Inequalities

open Finset Matrix Econometrics.MatrixAlgebra

variable {m k p : Type*} [Fintype m] [Fintype k] [Fintype p]

/-- Hansen, (B.15), p. 981, **Schwarz matrix inequality**, Frobenius norm:
`‖AB‖_F ≤ ‖A‖_F ‖B‖_F` (proof as in the book: the Schwarz inequality entry by entry). -/
theorem eq_B_15_frobenius (A : Matrix m k ℝ) (B : Matrix k p ℝ) :
    fnorm (A * B) ≤ fnorm A * fnorm B := by
  have hA : 0 ≤ ∑ i, ∑ j, A i j ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [fnorm, fnorm, fnorm, ← Real.sqrt_mul hA]
  apply Real.sqrt_le_sqrt
  calc ∑ i, ∑ l, (A * B) i l ^ 2
      ≤ ∑ i, ∑ l, (∑ j, A i j ^ 2) * (∑ j, B j l ^ 2) := by
        refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
        rw [mul_apply]
        exact sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ i, ∑ j, A i j ^ 2) * ∑ l, ∑ j, B j l ^ 2 := by
        rw [sum_mul_sum]
    _ = (∑ i, ∑ j, A i j ^ 2) * ∑ j, ∑ l, B j l ^ 2 := by
        congr 1
        exact sum_comm

/-- Hansen, (B.15), p. 981, **Schwarz matrix inequality**, spectral norm: `‖AB‖ ≤ ‖A‖‖B‖`
(the spectral norm is an induced norm). -/
theorem eq_B_15_spectral [DecidableEq k] [DecidableEq p] (A : Matrix m k ℝ) (B : Matrix k p ℝ) :
    snorm (A * B) ≤ snorm A * snorm B := by
  have hnnA : 0 ≤ snorm A := by
    by_cases hq : 0 < Fintype.card k
    · rw [norms_snorm_def A hq]; exact Real.sqrt_nonneg _
    · rw [norms_snorm_of_card A hq]
  have hnnB : 0 ≤ snorm B := by
    by_cases hq : 0 < Fintype.card p
    · rw [norms_snorm_def B hq]; exact Real.sqrt_nonneg _
    · rw [norms_snorm_of_card B hq]
  by_cases hk : 0 < Fintype.card k
  · by_cases hp : 0 < Fintype.card p
    · exact norms_snorm_mul_le A B hk hp
    · rw [norms_snorm_of_card _ hp]
      exact mul_nonneg hnnA hnnB
  · have : IsEmpty k := Fintype.card_eq_zero_iff.mp (by omega)
    have h0 : A * B = 0 := by ext i j; simp [mul_apply]
    have hF : fnorm (A * B) = 0 := by rw [h0]; simp [fnorm]
    exact ((eq_A_18 _).trans hF.le).trans (mul_nonneg hnnA hnnB)

/-- Hansen, (B.16), p. 981, **triangle inequality**, Frobenius norm (proof as in the book:
`‖A + B‖_F = ‖vec(A) + vec(B)‖` and (B.14)). -/
theorem eq_B_16_frobenius (A B : Matrix m k ℝ) : fnorm (A + B) ≤ fnorm A + fnorm B := by
  rw [(norms_fnorm_eq _).1, (norms_fnorm_eq A).1, (norms_fnorm_eq B).1, vec_add]
  exact eq_B_14 _ _

/-- Hansen, (B.16), p. 981, **triangle inequality**, spectral norm. -/
theorem eq_B_16_spectral [DecidableEq k] (A B : Matrix m k ℝ) :
    snorm (A + B) ≤ snorm A + snorm B := by
  by_cases hk : 0 < Fintype.card k
  · exact norms_snorm_add_le A B hk
  · simp [norms_snorm_of_card _ hk]

/-- `|λᵢ| ≤ ‖A‖` for every eigenvalue of a symmetric `A`. -/
theorem matrices_abs_eigenvalue_le [DecidableEq k] {A : Matrix k k ℝ} (hA : A.IsHermitian)
    (i : k) : |hA.eigenvalues i| ≤ snorm A := by
  have hk : 0 < Fintype.card k := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [(norms_snorm_symmetric hA hk (1 : Matrix k k ℝ)).1]
  exact Finset.le_sup' (fun i => |hA.eigenvalues i|) (Finset.mem_univ i)

/-- Hansen, (B.17), p. 981, **trace inequality**: for symmetric `A` and `B ≥ 0`,
`tr(AB) ≤ ‖A‖ tr(B)`. Proof as in the book: `A = HΛH'`, `C = H'BH` has `Cⱼⱼ ≥ 0`, and
`tr(AB) = ∑ λⱼCⱼⱼ ≤ maxⱼ|λⱼ| tr(C) = ‖A‖ tr(B)`. -/
theorem eq_B_17 [DecidableEq k] {A B : Matrix k k ℝ} (hA : A.IsHermitian) (hB : B.PosSemidef) :
    (A * B).trace ≤ snorm A * B.trace := by
  set H := eigenH hA
  set C := Hᵀ * B * H with hC
  obtain ⟨hdec, hHH⟩ := theorem_A_3 hA
  have hHH' : H * Hᵀ = 1 := (eigen_H_orthonormal hA).2
  have hCdiag : ∀ j, 0 ≤ C j j := fun j => by
    have := hB.conjTranspose_mul_mul_same H
    simpa [conjTranspose_eq_transpose_of_trivial] using this.diag_nonneg (i := j)
  have htrC : C.trace = B.trace := by
    rw [hC, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hHH', Matrix.mul_one]
  have htrAB : (A * B).trace = ∑ j, hA.eigenvalues j * C j j := by
    have hAB : A * B = H * (diagonal hA.eigenvalues * Hᵀ * B) := by
      conv_lhs => rw [hdec]
      simp only [Matrix.mul_assoc, H]
    calc (A * B).trace = (H * (diagonal hA.eigenvalues * Hᵀ * B)).trace := by rw [hAB]
      _ = (diagonal hA.eigenvalues * Hᵀ * B * H).trace := trace_mul_comm _ _
      _ = (diagonal hA.eigenvalues * C).trace := by simp only [C, Matrix.mul_assoc]
      _ = ∑ j, hA.eigenvalues j * C j j := by simp [trace, diagonal_mul]
  rw [htrAB, ← htrC, trace, mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp only [diag_apply]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (matrices_abs_eigenvalue_le hA j))
    (hCdiag j)

/-- Hansen, (B.18), p. 981, **quadratic inequality**: for symmetric `A`, `b'Ab ≤ ‖A‖ b'b`
(proof as in the book: (B.17) with `B = bb'`). -/
theorem eq_B_18 [DecidableEq k] {A : Matrix k k ℝ} (hA : A.IsHermitian) (b : k → ℝ) :
    b ⬝ᵥ (A *ᵥ b) ≤ snorm A * (b ⬝ᵥ b) := by
  have hB : (vecMulVec b b).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star b
  have h := eq_B_17 hA hB
  have h1 : (A * vecMulVec b b).trace = b ⬝ᵥ (A *ᵥ b) := by
    rw [trace, dotProduct]
    refine sum_congr rfl fun i _ => ?_
    simp only [diag_apply, mul_apply, vecMulVec_apply, mulVec, dotProduct, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have h2 : (vecMulVec b b).trace = b ⬝ᵥ b := by
    simp [trace, vecMulVec_apply, dotProduct]
  rwa [h1, h2] at h

/-- Hansen, (B.19), p. 981, **strong Schwarz matrix inequality**: `‖AB‖_F ≤ ‖A‖ ‖B‖_F`. Proof as
in the book: `‖AB‖_F² = tr(A'A BB') ≤ ‖A'A‖ tr(BB') = ‖A‖² ‖B‖_F²` by (B.17). -/
theorem eq_B_19 [DecidableEq k] (A : Matrix m k ℝ) (B : Matrix k p ℝ) :
    fnorm (A * B) ≤ snorm A * fnorm B := by
  by_cases hk : 0 < Fintype.card k
  · have hAA : (Aᵀ * A).IsHermitian := mp_gram_isHermitian A
    have hBB : (B * Bᵀ).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose B
    have h := eq_B_17 hAA hBB
    rw [(norms_snorm_symmetric hAA hk A).2] at h
    have hS0 : 0 ≤ snorm A := by rw [norms_snorm_def A hk]; exact Real.sqrt_nonneg _
    have hlhs : (A * B)ᵀ * (A * B) = Bᵀ * (Aᵀ * A * B) := by
      rw [transpose_mul]; simp only [Matrix.mul_assoc]
    have htr1 : ((A * B)ᵀ * (A * B)).trace = (Aᵀ * A * (B * Bᵀ)).trace := by
      rw [hlhs, trace_mul_comm, ← Matrix.mul_assoc]
    have htr2 : (B * Bᵀ).trace = (Bᵀ * B).trace := trace_mul_comm _ _
    rw [(norms_fnorm_eq (A * B)).2, (norms_fnorm_eq B).2, htr1]
    rw [htr2] at h
    calc Real.sqrt ((Aᵀ * A * (B * Bᵀ)).trace)
        ≤ Real.sqrt (snorm A ^ 2 * (Bᵀ * B).trace) := Real.sqrt_le_sqrt h
      _ = snorm A * Real.sqrt (Bᵀ * B).trace := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hS0]
  · have : IsEmpty k := Fintype.card_eq_zero_iff.mp (by omega)
    have h0 : A * B = 0 := by ext i j; simp [mul_apply]
    rw [h0]
    simp only [fnorm, Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_const_zero, Real.sqrt_zero]
    rw [norms_snorm_of_card A hk, zero_mul]

/-- Hansen, (B.20), p. 981, **norm equivalence**: for `A` of rank `r`,
`‖A‖ ≤ ‖A‖_F ≤ √r ‖A‖` (proved as F1's (A.18) and (A.19), as the book says). -/
theorem eq_B_20 [DecidableEq k] (A : Matrix m k ℝ) :
    snorm A ≤ fnorm A ∧ fnorm A ≤ Real.sqrt A.rank * snorm A :=
  ⟨eq_A_18 A, eq_A_19 A⟩

/-- For `B ≥ 0` with eigenvalues in `[lo, hi]`, `lo ≥ 0`:
`lo · x'Bx ≤ (Bx)'(Bx) ≤ hi · x'Bx`. -/
theorem matrices_sq_quad_bounds [DecidableEq k] {B : Matrix k k ℝ} (hB : B.PosSemidef)
    (x : k → ℝ) (lo hi : ℝ) (hlo : ∀ i, lo ≤ hB.1.eigenvalues i)
    (hhi : ∀ i, hB.1.eigenvalues i ≤ hi) :
    lo * (x ⬝ᵥ (B *ᵥ x)) ≤ (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ∧
      (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ hi * (x ⬝ᵥ (B *ᵥ x)) := by
  have hB1 := hB.1
  set H := eigenH hB1
  set z := Hᵀ *ᵥ x
  obtain ⟨hdec, hHH⟩ := theorem_A_3 hB1
  have hHBx : Hᵀ *ᵥ (B *ᵥ x) = diagonal hB1.eigenvalues *ᵥ z := by
    conv_lhs => rw [hdec]
    rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hHH,
      Matrix.one_mul, ← mulVec_mulVec]
  have hsq : (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = ∑ i, hB1.eigenvalues i ^ 2 * z i ^ 2 := by
    rw [eigen_dotProduct_self hB1 (B *ᵥ x), hHBx]
    simp only [mulVec_diagonal]
    exact sum_congr rfl fun i _ => by ring
  have hq : x ⬝ᵥ (B *ᵥ x) = ∑ i, hB1.eigenvalues i * z i ^ 2 := eigen_quadForm hB1 x
  have hnn : ∀ i, 0 ≤ hB1.eigenvalues i := fun i => hB.eigenvalues_nonneg i
  rw [hsq, hq, mul_sum, mul_sum]
  constructor
  · refine sum_le_sum fun i _ => ?_
    have : lo * hB1.eigenvalues i ≤ hB1.eigenvalues i ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hlo i) (hnn i)
    nlinarith [sq_nonneg (z i)]
  · refine sum_le_sum fun i _ => ?_
    have : hB1.eigenvalues i ^ 2 ≤ hi * hB1.eigenvalues i := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hhi i) (hnn i)
    nlinarith [sq_nonneg (z i)]

/-- Hansen, (B.21), p. 981, in real form: if `x + iy ≠ 0` is an eigenvector of `AB` with
eigenvalue `a + ib`, i.e. `ABx = ax - by` and `ABy = bx + ay`, where `A, B ≥ 0` are symmetric,
then `b = 0` and `λ_min(A)λ_min(B) ≤ a ≤ λ_max(A)λ_max(B)`. -/
theorem matrices_eigen_real_form [DecidableEq k] {A B : Matrix k k ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hk : 0 < Fintype.card k) {a b : ℝ} {x y : k → ℝ}
    (hxy : x ≠ 0 ∨ y ≠ 0) (h1 : (A * B) *ᵥ x = a • x - b • y)
    (h2 : (A * B) *ᵥ y = b • x + a • y) :
    b = 0 ∧ hA.1.eigenvalues₀ ⟨Fintype.card k - 1, by omega⟩ *
        hB.1.eigenvalues₀ ⟨Fintype.card k - 1, by omega⟩ ≤ a ∧
      a ≤ hA.1.eigenvalues₀ ⟨0, hk⟩ * hB.1.eigenvalues₀ ⟨0, hk⟩ := by
  set loA := hA.1.eigenvalues₀ ⟨Fintype.card k - 1, by omega⟩
  set loB := hB.1.eigenvalues₀ ⟨Fintype.card k - 1, by omega⟩
  set hiA := hA.1.eigenvalues₀ ⟨0, hk⟩
  set hiB := hB.1.eigenvalues₀ ⟨0, hk⟩
  have hAs : Aᵀ = A := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hA.1.eq
  have hBs : Bᵀ = B := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hB.1.eq
  have hq : ∀ v : k → ℝ, 0 ≤ v ⬝ᵥ (B *ᵥ v) := fun v => by
    simpa using hB.dotProduct_mulVec_nonneg v
  have hqA : ∀ v : k → ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v) := fun v => by
    simpa using hA.dotProduct_mulVec_nonneg v
  -- symmetric bilinear identities
  have hsymB : ∀ v z : k → ℝ, v ⬝ᵥ (B *ᵥ z) = z ⬝ᵥ (B *ᵥ v) := fun v z => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hBs, dotProduct_comm]
  have hsymA : ∀ v z : k → ℝ, v ⬝ᵥ (A *ᵥ z) = z ⬝ᵥ (A *ᵥ v) := fun v z => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hAs, dotProduct_comm]
  have hBAB : ∀ v z : k → ℝ, v ⬝ᵥ (B *ᵥ ((A * B) *ᵥ z)) = (B *ᵥ v) ⬝ᵥ (A *ᵥ (B *ᵥ z)) := by
    intro v z
    rw [← mulVec_mulVec, dotProduct_mulVec v B, ← mulVec_transpose, hBs]
  set Q := x ⬝ᵥ (B *ᵥ x) + y ⬝ᵥ (B *ᵥ y)
  set R := (B *ᵥ x) ⬝ᵥ (A *ᵥ (B *ᵥ x)) + (B *ᵥ y) ⬝ᵥ (A *ᵥ (B *ᵥ y))
  have hQ0 : 0 ≤ Q := add_nonneg (hq x) (hq y)
  -- `a Q = R`
  have haQ : a * Q = R := by
    have e1 := hBAB x x
    have e2 := hBAB y y
    rw [h1, mulVec_sub, mulVec_smul, mulVec_smul, dotProduct_sub, dotProduct_smul,
      dotProduct_smul] at e1
    rw [h2, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul,
      dotProduct_smul] at e2
    simp only [smul_eq_mul] at e1 e2
    have hxy' := hsymB x y
    simp only [Q, R]
    linear_combination e1 + e2 + b * hxy'
  -- `b Q = 0`
  have hbQ : b * Q = 0 := by
    have e1 := hBAB x y
    have e2 := hBAB y x
    rw [h2, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul,
      dotProduct_smul] at e1
    rw [h1, mulVec_sub, mulVec_smul, mulVec_smul, dotProduct_sub, dotProduct_smul,
      dotProduct_smul] at e2
    simp only [smul_eq_mul] at e1 e2
    have hxy' := hsymB x y
    have hA' := hsymA (B *ᵥ x) (B *ᵥ y)
    simp only [Q]
    linear_combination e1 - e2 + hA' - a * hxy'
  -- eigenvalue bounds
  have hlA : ∀ i, loA ≤ hA.1.eigenvalues i := fun i => (extrema_eigenvalues_le hA.1 hk i).1
  have hhA : ∀ i, hA.1.eigenvalues i ≤ hiA := fun i => (extrema_eigenvalues_le hA.1 hk i).2
  have hlB : ∀ i, loB ≤ hB.1.eigenvalues i := fun i => (extrema_eigenvalues_le hB.1 hk i).1
  have hhB : ∀ i, hB.1.eigenvalues i ≤ hiB := fun i => (extrema_eigenvalues_le hB.1 hk i).2
  have hloB0 : 0 ≤ loB := by
    simp only [loB]
    rw [← (eigen_eigenvalues_eigenIdx hB.1 _).1]
    exact hB.eigenvalues_nonneg _
  have hloA0 : 0 ≤ loA := by
    simp only [loA]
    rw [← (eigen_eigenvalues_eigenIdx hA.1 _).1]
    exact hA.eigenvalues_nonneg _
  have hhiA0 : 0 ≤ hiA := hloA0.trans (hlA _ |>.trans (hhA (eigenIdx k ⟨0, hk⟩)))
  have hhiB0 : 0 ≤ hiB := hloB0.trans (hlB _ |>.trans (hhB (eigenIdx k ⟨0, hk⟩)))
  rcases hQ0.eq_or_lt with hQ | hQ
  · -- `Q = 0`: then `Bx = By = 0`, so `a = b = 0`, and `B` is singular
    have hx0 : x ⬝ᵥ (B *ᵥ x) = 0 := by linarith [hq x, hq y]
    have hy0 : y ⬝ᵥ (B *ᵥ y) = 0 := by linarith [hq x, hq y]
    have hBx : B *ᵥ x = 0 := hB.dotProduct_mulVec_zero_iff.mp (by simpa using hx0)
    have hBy : B *ᵥ y = 0 := hB.dotProduct_mulVec_zero_iff.mp (by simpa using hy0)
    have e1 : a • x - b • y = 0 := by rw [← h1, ← mulVec_mulVec, hBx, mulVec_zero]
    have e2 : b • x + a • y = 0 := by rw [← h2, ← mulVec_mulVec, hBy, mulVec_zero]
    have hab : a = 0 ∧ b = 0 := by
      have hx2 : (a ^ 2 + b ^ 2) • x = 0 := by
        have : (a ^ 2 + b ^ 2) • x = a • (a • x - b • y) + b • (b • x + a • y) := by
          ext i; simp [smul_eq_mul]; ring
        rw [this, e1, e2]; simp
      have hy2 : (a ^ 2 + b ^ 2) • y = 0 := by
        have : (a ^ 2 + b ^ 2) • y = a • (b • x + a • y) - b • (a • x - b • y) := by
          ext i; simp [smul_eq_mul]; ring
        rw [this, e1, e2]; simp
      have hs : a ^ 2 + b ^ 2 = 0 := by
        rcases hxy with hx | hy
        · exact (smul_eq_zero.mp hx2).resolve_right hx
        · exact (smul_eq_zero.mp hy2).resolve_right hy
      constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
    -- `λ_min(B) = 0`
    have hloB : loB = 0 := by
      obtain ⟨v, hv, hBv⟩ : ∃ v : k → ℝ, v ≠ 0 ∧ B *ᵥ v = 0 := by
        rcases hxy with hx | hy
        · exact ⟨x, hx, hBx⟩
        · exact ⟨y, hy, hBy⟩
      have hmin := (extrema_rayleigh_min hB.1 hk).2.1 v hv
      rw [hBv, dotProduct_zero, zero_div] at hmin
      exact le_antisymm hmin hloB0
    refine ⟨hab.2, ?_, ?_⟩
    · rw [hab.1, hloB, mul_zero]
    · rw [hab.1]; exact mul_nonneg hhiA0 hhiB0
  · refine ⟨by
      rcases mul_eq_zero.mp hbQ with h | h
      · exact h
      · exact absurd h hQ.ne', ?_, ?_⟩
    · -- lower bound
      have hu := (extrema_quad_bounds hA.1 (B *ᵥ x) loA hiA hlA hhA).1
      have hw := (extrema_quad_bounds hA.1 (B *ᵥ y) loA hiA hlA hhA).1
      have hu' := (matrices_sq_quad_bounds hB x loB hiB hlB hhB).1
      have hw' := (matrices_sq_quad_bounds hB y loB hiB hlB hhB).1
      have hR : loA * loB * Q ≤ R := by
        have := mul_le_mul_of_nonneg_left (add_le_add hu' hw') hloA0
        simp only [Q, R]
        nlinarith
      rw [← haQ] at hR
      exact le_of_mul_le_mul_right hR hQ
    · have hu := (extrema_quad_bounds hA.1 (B *ᵥ x) loA hiA hlA hhA).2
      have hw := (extrema_quad_bounds hA.1 (B *ᵥ y) loA hiA hlA hhA).2
      have hu' := (matrices_sq_quad_bounds hB x loB hiB hlB hhB).2
      have hw' := (matrices_sq_quad_bounds hB y loB hiB hlB hhB).2
      have hR : R ≤ hiA * hiB * Q := by
        have := mul_le_mul_of_nonneg_left (add_le_add hu' hw') hhiA0
        simp only [Q, R]
        nlinarith
      rw [← haQ] at hR
      exact le_of_mul_le_mul_right hR hQ

/-- Hansen, (B.21), p. 981, **eigenvalue product inequality**: for real symmetric `A ≥ 0` and
`B ≥ 0`, every (complex) eigenvalue `λ` of `AB` is real and
`λ_min(A)λ_min(B) ≤ λ ≤ λ_max(A)λ_max(B)`. -/
theorem eq_B_21 [DecidableEq k] {A B : Matrix k k ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hk : 0 < Fintype.card k) {lam : ℂ} {v : k → ℂ} (hv : v ≠ 0)
    (hAB : (A * B).map (fun r : ℝ => (r : ℂ)) *ᵥ v = lam • v) :
    lam.im = 0 ∧ hA.1.eigenvalues₀ ⟨Fintype.card k - 1, by omega⟩ *
        hB.1.eigenvalues₀ ⟨Fintype.card k - 1, by omega⟩ ≤ lam.re ∧
      lam.re ≤ hA.1.eigenvalues₀ ⟨0, hk⟩ * hB.1.eigenvalues₀ ⟨0, hk⟩ := by
  set x : k → ℝ := fun i => (v i).re
  set y : k → ℝ := fun i => (v i).im
  have hcomp : ∀ i, (((A * B).map (fun r : ℝ => (r : ℂ))) *ᵥ v) i =
      (((A * B) *ᵥ x) i : ℂ) + (((A * B) *ᵥ y) i : ℂ) * Complex.I := by
    intro i
    simp only [mulVec, dotProduct, map_apply, x, y]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← Complex.re_add_im (v j)]
    ring
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hv
    funext i
    apply Complex.ext
    · simpa [x] using congrFun hcon.1 i
    · simpa [y] using congrFun hcon.2 i
  have h1 : (A * B) *ᵥ x = lam.re • x - lam.im • y := by
    ext i
    have := congrArg Complex.re (hcomp i)
    rw [hAB] at this
    simp [x, y] at this
    simp [x, y, this]
  have h2 : (A * B) *ᵥ y = lam.im • x + lam.re • y := by
    ext i
    have := congrArg Complex.im (hcomp i)
    rw [hAB] at this
    simp [x, y] at this
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [x, y]
    linarith
  exact matrices_eigen_real_form hA hB hk hxy h1 h2

end Econometrics.Inequalities

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The matrix Cauchy–Schwarz inequality

Hansen (2022), (B.33), p. 982 (Tripathi, 1999), with the proof of §B.5, pp. 988–989.

For random vectors `X ∈ ℝ^m`, `Y ∈ ℝ^ℓ` with finite second moments and **any** generalised
inverse `G` of `E[XX']` (`E[XX'] G E[XX'] = E[XX']`, F1's `IsGenInverse`),
`E[YX'] G E[XY'] ≤ E[YY']` in the Loewner order (`eq_B_33`).

The book's proof sets `e = Y - E[YX'](E[XX'])⁻ X` and uses `E[ee'] ≥ 0`. The calculation
`E[ee'] = E[YY'] - E[YX'](E[XX'])⁻E[XY']` needs the columns of `E[XY']` to lie in the range of
`E[XX']`, which the book does not mention. Here this is proved (`mcs_range`): with `P` the
Moore–Penrose inverse of `Q = E[XX']` and `R = I - QP`, `E[(RX)(RX)'] = RQR' = 0`, so `RX = 0`
almost surely and `R E[XY'] = 0`. Then `E[XY'] = QC` with `C = P E[XY']`, the expression
`E[YX'] G E[XY'] = C'QC` does not depend on the choice of `G`, and `e = Y - C'X` gives
`E[ee'] = E[YY'] - C'QC ≥ 0`.

`E[UV']` is `mcsMoment U V μ`, the matrix of `∫ Uᵢ Vⱼ`.
-/

namespace Econometrics.Inequalities

open MeasureTheory Matrix Econometrics.MatrixAlgebra

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]

/-- Hansen, §B.4: the cross-moment matrix `E[UV']`, with entries `∫ Uᵢ Vⱼ dμ`. -/
noncomputable def mcsMoment (U : Ω → a → ℝ) (V : Ω → b → ℝ) (μ : Measure Ω) : Matrix a b ℝ :=
  Matrix.of fun i j => ∫ ω, U ω i * V ω j ∂μ

omit [Fintype a] [Fintype b] in
/-- The product of two `L²` functions is integrable. -/
theorem mcs_integrable_mul {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω => f ω * g ω) μ := by
  have : ENNReal.HolderTriple 2 2 1 := ⟨by rw [inv_one, ENNReal.inv_two_add_inv_two]⟩
  exact hf.integrable_mul hg

omit [Fintype a] [Fintype b] in
/-- `E[UV']' = E[VU']`. -/
theorem mcs_moment_transpose (U : Ω → a → ℝ) (V : Ω → b → ℝ) :
    (mcsMoment U V μ)ᵀ = mcsMoment V U μ := by
  ext i j
  simp only [transpose_apply, mcsMoment, of_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)

omit [Fintype b] [Fintype c] in
/-- Coordinates of `M U` are in `L²` when those of `U` are. -/
theorem mcs_memLp_mulVec (M : Matrix c a ℝ) {U : Ω → a → ℝ}
    (hU : ∀ i, MemLp (fun ω => U ω i) 2 μ) (i : c) :
    MemLp (fun ω => (M *ᵥ U ω) i) 2 μ := by
  simp only [mulVec, dotProduct]
  exact memLp_finsetSum _ fun k _ => (hU k).const_mul (M i k)

omit [Fintype b] [Fintype c] in
/-- `E[(MU)V'] = M E[UV']`. -/
theorem mcs_moment_mulVec_left (M : Matrix c a ℝ) {U : Ω → a → ℝ} {V : Ω → b → ℝ}
    (hU : ∀ i, MemLp (fun ω => U ω i) 2 μ) (hV : ∀ j, MemLp (fun ω => V ω j) 2 μ) :
    mcsMoment (fun ω => M *ᵥ U ω) V μ = M * mcsMoment U V μ := by
  ext i j
  simp only [mcsMoment, of_apply, mul_apply, mulVec, dotProduct, Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ => ?_]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
  · simp_rw [mul_assoc]
    exact (mcs_integrable_mul (hU k) (hV j)).const_mul _

omit [Fintype a] [Fintype c] in
/-- `E[U(NV)'] = E[UV'] N'`. -/
theorem mcs_moment_mulVec_right (N : Matrix c b ℝ) {U : Ω → a → ℝ} {V : Ω → b → ℝ}
    (hU : ∀ i, MemLp (fun ω => U ω i) 2 μ) (hV : ∀ j, MemLp (fun ω => V ω j) 2 μ) :
    mcsMoment U (fun ω => N *ᵥ V ω) μ = mcsMoment U V μ * Nᵀ := by
  rw [← transpose_transpose (mcsMoment U _ μ), mcs_moment_transpose,
    mcs_moment_mulVec_left N hV hU, transpose_mul, mcs_moment_transpose]

omit [Fintype a] [Fintype b] in
/-- `E[(U - U')V'] = E[UV'] - E[U'V']`. -/
theorem mcs_moment_sub_left {U U' : Ω → a → ℝ} {V : Ω → b → ℝ}
    (hU : ∀ i, MemLp (fun ω => U ω i) 2 μ) (hU' : ∀ i, MemLp (fun ω => U' ω i) 2 μ)
    (hV : ∀ j, MemLp (fun ω => V ω j) 2 μ) :
    mcsMoment (fun ω => U ω - U' ω) V μ = mcsMoment U V μ - mcsMoment U' V μ := by
  ext i j
  simp only [mcsMoment, of_apply, Matrix.sub_apply, Pi.sub_apply, sub_mul]
  exact integral_sub (mcs_integrable_mul (hU i) (hV j)) (mcs_integrable_mul (hU' i) (hV j))

omit [Fintype a] [Fintype b] in
/-- `E[U(V - V')'] = E[UV'] - E[UV'']`. -/
theorem mcs_moment_sub_right {U : Ω → a → ℝ} {V V' : Ω → b → ℝ}
    (hU : ∀ i, MemLp (fun ω => U ω i) 2 μ) (hV : ∀ j, MemLp (fun ω => V ω j) 2 μ)
    (hV' : ∀ j, MemLp (fun ω => V' ω j) 2 μ) :
    mcsMoment U (fun ω => V ω - V' ω) μ = mcsMoment U V μ - mcsMoment U V' μ := by
  rw [← transpose_transpose (mcsMoment U _ μ), mcs_moment_transpose,
    mcs_moment_sub_left hV hV' hU, transpose_sub, mcs_moment_transpose, mcs_moment_transpose]

omit [Fintype a] in
/-- `E[UU'] ≥ 0`: its quadratic form is `v'E[UU']v = E[(v'U)²]`. -/
theorem mcs_moment_posSemidef [Finite a] {U : Ω → a → ℝ} (hU : ∀ i, MemLp (fun ω => U ω i) 2 μ) :
    (mcsMoment U U μ).PosSemidef := by
  have := Fintype.ofFinite a
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, mcs_moment_transpose]
  · have hint : ∀ i j, Integrable (fun ω => v i * v j * (U ω i * U ω j)) μ := fun i j =>
      (mcs_integrable_mul (hU i) (hU j)).const_mul _
    have hpt : ∀ ω, (v ⬝ᵥ U ω) ^ 2 = ∑ i, ∑ j, v i * v j * (U ω i * U ω j) := by
      intro ω
      simp only [dotProduct, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hq : star v ⬝ᵥ (mcsMoment U U μ *ᵥ v) = ∫ ω, (v ⬝ᵥ U ω) ^ 2 ∂μ := by
      calc star v ⬝ᵥ (mcsMoment U U μ *ᵥ v)
          = ∑ i, ∑ j, v i * v j * ∫ ω, U ω i * U ω j ∂μ := by
            simp only [star_trivial, mcsMoment, dotProduct, mulVec, of_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i, ∫ ω, ∑ j, v i * v j * (U ω i * U ω j) ∂μ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [integral_finsetSum _ fun j _ => hint i j]
            exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
        _ = ∫ ω, ∑ i, ∑ j, v i * v j * (U ω i * U ω j) ∂μ :=
            (integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j).symm
        _ = ∫ ω, (v ⬝ᵥ U ω) ^ 2 ∂μ :=
            integral_congr_ae (Filter.Eventually.of_forall fun ω => (hpt ω).symm)
    rw [hq]
    exact integral_nonneg fun ω => sq_nonneg _

omit [Fintype a] [Fintype b] in
/-- If `E[Wᵢ²] = 0` then `E[WV'] = 0`'s `i`-th row vanishes. -/
theorem mcs_moment_row_zero {W : Ω → a → ℝ} {V : Ω → b → ℝ} (i : a)
    (hW : MemLp (fun ω => W ω i) 2 μ) (hWi : ∫ ω, W ω i * W ω i ∂μ = 0) (j : b) :
    mcsMoment W V μ i j = 0 := by
  have h0 : (fun ω => W ω i * W ω i) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg _)
      (mcs_integrable_mul hW hW)).mp hWi
  simp only [mcsMoment, of_apply]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h0] with ω hω
  simp only [Pi.zero_apply, mul_self_eq_zero] at hω
  simp [hω]

variable [DecidableEq a]

omit [Fintype b] in
/-- The columns of `E[XY']` lie in the range of `E[XX']`: `E[XX'] P E[XY'] = E[XY']` for the
Moore–Penrose inverse `P` of `E[XX']`. -/
theorem mcs_range {X : Ω → a → ℝ} {Y : Ω → b → ℝ} (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω => Y ω j) 2 μ) :
    mcsMoment X X μ * pinv (mcsMoment X X μ) * mcsMoment X Y μ = mcsMoment X Y μ := by
  set Q := mcsMoment X X μ
  set P := pinv Q
  obtain ⟨hQPQ, -, hQPs, -⟩ := mp_pinv_isMoorePenrose Q
  set R : Matrix a a ℝ := 1 - Q * P with hR
  have hRQ : R * Q = 0 := by rw [hR, Matrix.sub_mul, Matrix.one_mul, hQPQ, sub_self]
  have hRs : Rᵀ = R := by rw [hR, transpose_sub, transpose_one, hQPs]
  have hW := mcs_memLp_mulVec R hX
  have hWW : mcsMoment (fun ω => R *ᵥ X ω) (fun ω => R *ᵥ X ω) μ = 0 := by
    rw [mcs_moment_mulVec_left R hX hW, mcs_moment_mulVec_right R hX hX, ← Matrix.mul_assoc,
      hRQ, Matrix.zero_mul]
  have hRB : R * mcsMoment X Y μ = 0 := by
    rw [← mcs_moment_mulVec_left R hX hY]
    ext i j
    refine mcs_moment_row_zero i (hW i) ?_ j
    have := congrFun (congrFun hWW i) i
    simpa [mcsMoment] using this
  have : mcsMoment X Y μ - Q * P * mcsMoment X Y μ = 0 := by
    rw [← hRB, hR, Matrix.sub_mul, Matrix.one_mul]
  exact (sub_eq_zero.mp this).symm

omit [Fintype b] [DecidableEq a] in
/-- Hansen, (B.33), p. 982, **matrix Cauchy–Schwarz inequality** (Tripathi, 1999): for random
`X ∈ ℝ^m`, `Y ∈ ℝ^ℓ` with finite second moments and any generalised inverse `G` of `E[XX']`,
`E[YX'] G E[XY'] ≤ E[YY']`, i.e. `E[YY'] - E[YX'](E[XX'])⁻E[XY']` is positive semi-definite. -/
theorem eq_B_33 [Finite b] {X : Ω → a → ℝ} {Y : Ω → b → ℝ} (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω => Y ω j) 2 μ) {G : Matrix a a ℝ}
    (hG : IsGenInverse (mcsMoment X X μ) G) :
    (mcsMoment Y Y μ - mcsMoment Y X μ * G * mcsMoment X Y μ).PosSemidef := by
  classical
  have := Fintype.ofFinite b
  set Q := mcsMoment X X μ with hQ
  set B := mcsMoment X Y μ with hB
  set C := pinv Q * B with hC
  have hQC : Q * C = B := by rw [hC, ← Matrix.mul_assoc]; exact mcs_range hX hY
  have hQs : Qᵀ = Q := mcs_moment_transpose X X
  have hYX : mcsMoment Y X μ = Bᵀ := (mcs_moment_transpose X Y).symm
  have hBGB : Bᵀ * G * B = Cᵀ * Q * C := by
    rw [← hQC, transpose_mul, hQs]
    calc Cᵀ * Q * G * (Q * C) = Cᵀ * (Q * G * Q) * C := by simp only [Matrix.mul_assoc]
      _ = Cᵀ * Q * C := by rw [hG]
  have hZ := mcs_memLp_mulVec Cᵀ hX
  have he : ∀ j, MemLp (fun ω => (Y ω - Cᵀ *ᵥ X ω) j) 2 μ := fun j => (hY j).sub (hZ j)
  have hee : mcsMoment (fun ω => Y ω - Cᵀ *ᵥ X ω) (fun ω => Y ω - Cᵀ *ᵥ X ω) μ =
      mcsMoment Y Y μ - Cᵀ * Q * C := by
    rw [mcs_moment_sub_left hY hZ he, mcs_moment_sub_right hY hY hZ,
      mcs_moment_sub_right hZ hY hZ, mcs_moment_mulVec_left Cᵀ hX hY,
      mcs_moment_mulVec_left Cᵀ hX hZ, mcs_moment_mulVec_right Cᵀ hX hX,
      mcs_moment_mulVec_right Cᵀ hY hX, hYX, ← hB, ← hQ, transpose_transpose]
    have h1 : Bᵀ * C = Cᵀ * Q * C := by rw [← hQC, transpose_mul, hQs, Matrix.mul_assoc]
    have h2 : Cᵀ * B = Cᵀ * Q * C := by rw [← hQC, Matrix.mul_assoc]
    rw [h1, ← h2, hQC]
    abel
  rw [hYX, hBGB, ← hee]
  exact mcs_moment_posSemidef he

end Econometrics.Inequalities

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Rademacher variables: the exponential, Khintchine and maximal Khintchine inequalities

Hansen (2022), Appendix B.4, pp. 983–984 ((B.43), (B.45), (B.46)), with the proofs of §B.5,
pp. 992–994.

A Rademacher variable takes the values `±1` with probability `1/2` each. Its law is
`rademacher = ½(δ₁ + δ₋₁)` (`rademacher_isProbabilityMeasure`, `rademacher_integral`), with
moment generating function `cosh t` (`rademacher_mgf`). For independent Rademacher
`ε₁, …, εₙ` the vector `ε` is uniform on the `2ⁿ` sign vectors, so
`E f(ε) = 2⁻ⁿ ∑_{s ∈ {±1}ⁿ} f(s)` for every `f` (`rademacher_integral_eq_radAvg`). The
inequalities are proved first for the finite sign average `radAvg` (deterministic statements,
used again for symmetrisation in later modules), then transferred to random variables.

* (B.66) `(e^{-u} + e^{u})/2 ≤ e^{u²/2}` (`eq_B_66`) and the exponential inequality
  `E exp(∑ aᵢεᵢ) ≤ exp(∑ aᵢ²/2)` (`radAvg_exp_le`, `eq_B_43`), by the book's argument.
* Khintchine's inequality `E|∑ aᵢεᵢ|^r ≤ K_r (∑ aᵢ²)^{r/2}` for every `r > 0`
  (`radAvg_khintchine`, `eq_B_45`). For `r ≤ 2`, `K_r = 1` as in the book (Lyapunov and
  `E(∑ aᵢεᵢ)² = ∑ aᵢ²`, `radAvg_sq`). For `r > 2` the book's constant
  `2^{r/2}Γ((r+1)/2)/π^{1/2}` comes from a limit argument (the central limit theorem and uniform
  integrability, after a rearrangement argument it leaves partly informal); here the inequality
  is proved with the explicit constant `K_r = 2(r/e)^{r/2}` (`khintchineConst`), from the
  exponential inequality and `y^r ≤ (r/λ)^r e^{λy - r}` (`rad_rpow_le_exp`). This is a
  departure (docs/corrections.md); the constant is finite, which is all later chapters use.
* The maximal Khintchine inequality
  `E max_{j ≤ J} |∑ᵢ aⱼᵢεᵢ| ≤ 2(log J)^{1/2} max_j (∑ᵢ aⱼᵢ²)^{1/2}` for `J ≥ 2`
  (`radAvg_max_khintchine`, `eq_B_46`), by the book's argument.
-/

namespace Econometrics.Inequalities

open MeasureTheory ProbabilityTheory Real Finset

/-! ### Sign vectors and their average -/

/-- The sign attached to a Boolean: `true ↦ 1`, `false ↦ -1`. -/
def radSign (b : Bool) : ℝ := if b then 1 else -1

/-- `radSign b ^ 2 = 1`. -/
theorem rad_sign_sq (b : Bool) : radSign b ^ 2 = 1 := by cases b <;> simp [radSign]

/-- `|radSign b| = 1`. -/
theorem rad_abs_sign (b : Bool) : |radSign b| = 1 := by cases b <;> simp [radSign]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The average over the `2ⁿ` sign vectors, `2⁻ⁿ ∑_{s} f(s)`; for independent Rademacher
variables this is `E f(ε)` (`rademacher_integral_eq_radAvg`). -/
noncomputable def radAvg (f : (ι → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ s, f s

/-- The number of sign vectors is `2ⁿ`. -/
theorem rad_card : (Fintype.card (ι → Bool) : ℝ) = 2 ^ Fintype.card ι := by
  rw [Fintype.card_fun, Fintype.card_bool]; push_cast; ring

/-- The average of a constant. -/
theorem radAvg_const (c : ℝ) : radAvg (fun _ : ι → Bool => c) = c := by
  rw [radAvg, sum_const, card_univ, nsmul_eq_mul, rad_card, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

/-- The average is monotone. -/
theorem radAvg_mono {f g : (ι → Bool) → ℝ} (h : ∀ s, f s ≤ g s) : radAvg f ≤ radAvg g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => h s) (by positivity)

/-- The average is additive. -/
theorem radAvg_add (f g : (ι → Bool) → ℝ) :
    radAvg (fun s => f s + g s) = radAvg f + radAvg g := by
  simp only [radAvg, sum_add_distrib, mul_add]

/-- The average is homogeneous. -/
theorem radAvg_const_mul (c : ℝ) (f : (ι → Bool) → ℝ) :
    radAvg (fun s => c * f s) = c * radAvg f := by
  simp only [radAvg, ← mul_sum]; ring

/-- The average commutes with finite sums. -/
theorem radAvg_sum {κ : Type*} (t : Finset κ) (f : κ → (ι → Bool) → ℝ) :
    radAvg (fun s => ∑ k ∈ t, f k s) = ∑ k ∈ t, radAvg (f k) := by
  simp only [radAvg, mul_sum]
  exact sum_comm

/-- The average of a nonnegative function is nonnegative. -/
theorem radAvg_nonneg {f : (ι → Bool) → ℝ} (h : ∀ s, 0 ≤ f s) : 0 ≤ radAvg f :=
  mul_nonneg (by positivity) (sum_nonneg fun s _ => h s)

/-- The average of a product over coordinates: `2⁻ⁿ ∑_s ∏ᵢ gᵢ(sᵢ) = ∏ᵢ (gᵢ(1) + gᵢ(-1))/2`
(independence of the coordinates of a uniform sign vector). -/
theorem radAvg_prod (g : ι → Bool → ℝ) :
    radAvg (fun s => ∏ i, g i (s i)) = ∏ i, (g i true + g i false) / 2 := by
  rw [radAvg, ← Fintype.prod_sum, prod_div_distrib, prod_const, card_univ]
  simp only [Fintype.sum_bool]
  rw [div_eq_inv_mul]

/-- The average is invariant under flipping all signs. -/
theorem radAvg_neg (f : (ι → Bool) → ℝ) : radAvg (fun s => f (fun i => !s i)) = radAvg f := by
  simp only [radAvg]
  congr 1
  exact Fintype.sum_equiv ((⟨fun s i => !s i, fun s i => !s i, fun s => by funext i; simp,
    fun s => by funext i; simp⟩ : (ι → Bool) ≃ (ι → Bool))) _ _ (fun s => rfl)

/-! ### The exponential inequality -/

/-- Hansen, (B.66), p. 992: `(e^{-u} + e^{u})/2 ≤ e^{u²/2}` (the book compares the series
term by term using `(2k)! ≥ 2ᵏk!`). -/
theorem eq_B_66 (u : ℝ) : (exp (-u) + exp u) / 2 ≤ exp (u ^ 2 / 2) := by
  have h := cosh_le_exp_half_sq u
  rw [cosh_eq] at h
  linarith

/-- Hansen, (B.43), p. 983, for the uniform sign average: `2⁻ⁿ ∑_s exp(∑ aᵢsᵢ) ≤ exp(∑ aᵢ²/2)`.
Proof as in the book: independence factors the average, then (B.67)–(B.68). -/
theorem radAvg_exp_le (a : ι → ℝ) :
    radAvg (fun s => exp (∑ i, a i * radSign (s i))) ≤ exp ((∑ i, a i ^ 2) / 2) := by
  have h : radAvg (fun s => exp (∑ i, a i * radSign (s i))) =
      ∏ i, (exp (-a i) + exp (a i)) / 2 := by
    simp_rw [exp_sum]
    rw [radAvg_prod (fun i b => exp (a i * radSign b))]
    exact prod_congr rfl fun i _ => by simp [radSign, add_comm]
  rw [h, sum_div, exp_sum]
  exact prod_le_prod₀ (fun i _ => by positivity) (fun i _ => eq_B_66 (a i))

/-- The second moment of a Rademacher sum: `2⁻ⁿ ∑_s (∑ aᵢsᵢ)² = ∑ aᵢ²`. -/
theorem radAvg_sq (a : ι → ℝ) :
    radAvg (fun s => (∑ i, a i * radSign (s i)) ^ 2) = ∑ i, a i ^ 2 := by
  have hpair : ∀ i j : ι, radAvg (fun s => radSign (s i) * radSign (s j)) =
      if i = j then 1 else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      simp_rw [← sq, rad_sign_sq]
      exact radAvg_const 1
    · have := radAvg_prod (fun k b => (if k = i then radSign b else 1) *
        (if k = j then radSign b else 1))
      simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ite_true] at this
      rw [this]
      refine prod_eq_zero (mem_univ i) ?_
      simp [hij, radSign]
  calc radAvg (fun s => (∑ i, a i * radSign (s i)) ^ 2)
      = radAvg (fun s => ∑ i, ∑ j, a i * a j * (radSign (s i) * radSign (s j))) := by
        congr 1; funext s
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, a i * a j * (if i = j then 1 else 0) := by
        rw [radAvg_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [radAvg_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [radAvg_const_mul, hpair]
    _ = ∑ i, a i ^ 2 := by
        refine sum_congr rfl fun i _ => ?_
        simp [sq]

/-! ### Khintchine's inequality -/

/-- Hansen, (B.45), p. 984, the constant used here: `K_r = 1` for `r ≤ 2` (as in the book) and
`K_r = 2(r/e)^{r/2}` for `r > 2` (the book's `2^{r/2}Γ((r+1)/2)/π^{1/2}` comes from a limit
argument; see the module docstring). -/
noncomputable def khintchineConst (r : ℝ) : ℝ := if r ≤ 2 then 1 else 2 * (r / exp 1) ^ (r / 2)

/-- `K_r > 0`. -/
theorem khintchineConst_pos (r : ℝ) : 0 < khintchineConst r := by
  unfold khintchineConst
  split_ifs with h
  · exact one_pos
  · exact mul_pos two_pos (Real.rpow_pos_of_pos (div_pos (by linarith) (exp_pos 1)) _)

/-- The elementary bound behind the explicit Khintchine constant: for `y ≥ 0`, `λ > 0`,
`r > 0`, `y^r ≤ (r/λ)^r e^{λy - r}` (from `u ≤ e^{u-1}` with `u = λy/r`). -/
theorem rad_rpow_le_exp {y lam r : ℝ} (hy : 0 ≤ y) (hlam : 0 < lam) (hr : 0 < r) :
    y ^ r ≤ (r / lam) ^ r * exp (lam * y - r) := by
  set u := lam * y / r with hu
  have hu0 : 0 ≤ u := by positivity
  have h1 : u ≤ exp (u - 1) := by linarith [add_one_le_exp (u - 1)]
  have h2 : u ^ r ≤ exp (u - 1) ^ r := Real.rpow_le_rpow hu0 h1 hr.le
  rw [← Real.exp_mul] at h2
  have h3 : (u - 1) * r = lam * y - r := by rw [hu]; field_simp
  rw [h3, hu, Real.div_rpow (by positivity) hr.le, Real.mul_rpow hlam.le hy] at h2
  have hr' : 0 < r ^ r := by positivity
  have hl' : 0 < lam ^ r := by positivity
  rw [Real.div_rpow hr.le hlam.le]
  calc y ^ r = (lam ^ r * y ^ r / r ^ r) * (r ^ r / lam ^ r) := by field_simp
    _ ≤ exp (lam * y - r) * (r ^ r / lam ^ r) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

/-- `|x|^r = (x²)^{r/2}`. -/
theorem rad_abs_rpow_eq (x : ℝ) (r : ℝ) : |x| ^ r = (x ^ 2) ^ (r / 2) := by
  rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
  congr 1; push_cast; ring

/-- Hansen, (B.45), p. 984, **Khintchine's inequality** for the uniform sign average: for every
`r > 0`, `2⁻ⁿ ∑_s |∑ aᵢsᵢ|^r ≤ K_r (∑ aᵢ²)^{r/2}`. -/
theorem radAvg_khintchine (a : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    radAvg (fun s => |∑ i, a i * radSign (s i)| ^ r) ≤
      khintchineConst r * (∑ i, a i ^ 2) ^ (r / 2) := by
  set σ2 := ∑ i, a i ^ 2 with hσ2
  have hσ0 : 0 ≤ σ2 := sum_nonneg fun i _ => sq_nonneg _
  by_cases hr2 : r ≤ 2
  · -- Lyapunov: concavity of `z ↦ z^{r/2}` on `[0, ∞)`
    simp only [khintchineConst, hr2, ite_true, one_mul]
    have hconc := Real.concaveOn_rpow (p := r / 2) (by positivity) (by linarith)
    have hw : ∑ _s : ι → Bool, ((2 : ℝ) ^ Fintype.card ι)⁻¹ = 1 := by
      rw [sum_const, card_univ, nsmul_eq_mul, rad_card, mul_inv_cancel₀ (by positivity)]
    have hJ := hconc.le_map_sum (t := univ) (w := fun _ => ((2 : ℝ) ^ Fintype.card ι)⁻¹)
      (p := fun s => (∑ i, a i * radSign (s i)) ^ 2) (fun _ _ => by positivity) hw
      (fun s _ => Set.mem_Ici.mpr (sq_nonneg _))
    simp only [smul_eq_mul] at hJ
    rw [← mul_sum, ← mul_sum] at hJ
    have hsq := radAvg_sq a
    rw [radAvg] at hsq
    rw [hsq] at hJ
    simpa only [radAvg, rad_abs_rpow_eq] using hJ
  · push Not at hr2
    simp only [khintchineConst, not_le.mpr hr2, ite_false]
    rcases hσ0.eq_or_lt with h0 | hpos
    · -- all `aᵢ = 0`
      have ha : ∀ i, a i = 0 := fun i => by
        have := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i))).1 h0.symm i
          (mem_univ i)
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      have : radAvg (fun s => |∑ i, a i * radSign (s i)| ^ r) = 0 := by
        simp only [ha, zero_mul, sum_const_zero, abs_zero, Real.zero_rpow hr.ne']
        exact radAvg_const 0
      rw [this, ← h0, Real.zero_rpow (by positivity), mul_zero]
    · set lam := Real.sqrt r / Real.sqrt σ2 with hlam
      have hlam0 : 0 < lam := by positivity
      have hlam2 : lam ^ 2 * σ2 = r := by
        rw [hlam, div_pow, Real.sq_sqrt hr.le, Real.sq_sqrt hpos.le]
        field_simp
      -- pointwise bound
      have hpt : ∀ s : ι → Bool, |∑ i, a i * radSign (s i)| ^ r ≤
          (r / lam) ^ r * exp (-r) * (exp (∑ i, (lam * a i) * radSign (s i)) +
            exp (∑ i, (-(lam * a i)) * radSign (s i))) := by
        intro s
        set S := ∑ i, a i * radSign (s i)
        have h1 := rad_rpow_le_exp (abs_nonneg S) hlam0 hr
        have hS1 : ∑ i, (lam * a i) * radSign (s i) = lam * S := by
          simp only [S, mul_sum]; exact sum_congr rfl fun i _ => by ring
        have hS2 : ∑ i, (-(lam * a i)) * radSign (s i) = -(lam * S) := by
          simp only [S, mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
        rw [hS1, hS2]
        have he : exp (lam * |S| - r) = exp (-r) * exp (lam * |S|) := by
          rw [← exp_add]; ring_nf
        have hmax : exp (lam * |S|) ≤ exp (lam * S) + exp (-(lam * S)) := by
          rcases abs_cases S with ⟨h, -⟩ | ⟨h, -⟩
          · rw [h]; linarith [exp_pos (-(lam * S))]
          · rw [h]; ring_nf; linarith [exp_pos (lam * S)]
        calc |S| ^ r ≤ (r / lam) ^ r * exp (lam * |S| - r) := h1
          _ = (r / lam) ^ r * exp (-r) * exp (lam * |S|) := by rw [he]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hmax (by positivity)
      have hA := radAvg_exp_le (fun i => lam * a i)
      have hB := radAvg_exp_le (fun i => -(lam * a i))
      have hsq : ∑ i, (lam * a i) ^ 2 = r := by
        rw [← hlam2, hσ2, mul_sum]; exact sum_congr rfl fun i _ => by ring
      have hsq' : ∑ i, (-(lam * a i)) ^ 2 = r := by
        rw [← hsq]; exact sum_congr rfl fun i _ => by ring
      rw [hsq] at hA
      rw [hsq'] at hB
      calc radAvg (fun s => |∑ i, a i * radSign (s i)| ^ r)
          ≤ radAvg (fun s => (r / lam) ^ r * exp (-r) *
              (exp (∑ i, (lam * a i) * radSign (s i)) +
                exp (∑ i, (-(lam * a i)) * radSign (s i)))) := radAvg_mono hpt
        _ = (r / lam) ^ r * exp (-r) *
              (radAvg (fun s => exp (∑ i, (lam * a i) * radSign (s i))) +
                radAvg (fun s => exp (∑ i, (-(lam * a i)) * radSign (s i)))) := by
            rw [radAvg_const_mul, radAvg_add]
        _ ≤ (r / lam) ^ r * exp (-r) * (exp (r / 2) + exp (r / 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)
        _ = 2 * (r / exp 1) ^ (r / 2) * σ2 ^ (r / 2) := by
            have hrl0 : r / lam = Real.sqrt r * Real.sqrt σ2 := by
              have ha : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
              rw [hlam, div_div_eq_mul_div, div_eq_iff ha.ne']
              linear_combination (-Real.sqrt σ2) * Real.mul_self_sqrt hr.le
            have hsq : ∀ x : ℝ, 0 ≤ x → Real.sqrt x ^ r = x ^ (r / 2) := fun x hx => by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; congr 1; ring
            have hrl : (r / lam) ^ r = r ^ (r / 2) * σ2 ^ (r / 2) := by
              rw [hrl0, Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq r hr.le,
                hsq σ2 hpos.le]
            have hre : (r / exp 1) ^ (r / 2) = r ^ (r / 2) * exp (-(r / 2)) := by
              rw [Real.div_rpow hr.le (exp_pos 1).le, Real.exp_one_rpow, div_eq_mul_inv,
                ← exp_neg]
            have he : exp (-r) * exp (r / 2) = exp (-(r / 2)) := by
              rw [← exp_add]; ring_nf
            rw [hrl, hre]
            linear_combination (2 * r ^ (r / 2) * σ2 ^ (r / 2)) * he

/-! ### The maximal Khintchine inequality -/

omit [Fintype ι] [DecidableEq ι] in
/-- For `J ≥ 2` the index set `{1, …, J}` is nonempty. -/
theorem rad_fin_nonempty {J : ℕ} (hJ : 2 ≤ J) : (univ : Finset (Fin J)).Nonempty :=
  ⟨⟨0, by omega⟩, mem_univ _⟩

/-- Hansen, (B.46), p. 984, **maximal Khintchine inequality** for the uniform sign average: for
`J ≥ 2` and real `aⱼᵢ`, `2⁻ⁿ ∑_s maxⱼ |∑ᵢ aⱼᵢsᵢ| ≤ 2(log J)^{1/2} maxⱼ (∑ᵢ aⱼᵢ²)^{1/2}`.
Proof as in the book ((B.74)–(B.75)): Jensen for `exp`, the exponential inequality, and the
choice `C = maxⱼ (∑ᵢ aⱼᵢ²/(2 log 2J))^{1/2}`. -/
theorem radAvg_max_khintchine {J : ℕ} (hJ : 2 ≤ J) (a : Fin J → ι → ℝ) :
    radAvg (fun s => univ.sup' (rad_fin_nonempty hJ)
        (fun j => |∑ i, a j i * radSign (s i)|)) ≤
      2 * Real.sqrt (Real.log J) * univ.sup' (rad_fin_nonempty hJ)
        (fun j => Real.sqrt (∑ i, a j i ^ 2)) := by
  have hne : (univ : Finset (Fin J)).Nonempty := rad_fin_nonempty hJ
  set M := univ.sup' hne (fun j => Real.sqrt (∑ i, a j i ^ 2)) with hM
  set m := fun s : ι → Bool => univ.sup' hne (fun j => |∑ i, a j i * radSign (s i)|)
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans
    (le_sup' (fun j => Real.sqrt (∑ i, a j i ^ 2)) (mem_univ (⟨0, by omega⟩ : Fin J)))
  have hJ1 : (1 : ℝ) < J := by exact_mod_cast (by omega : 1 < J)
  have hlogJ : 0 < Real.log J := Real.log_pos hJ1
  have hlog2J : 0 < Real.log (2 * J) := Real.log_pos (by linarith)
  have hfinal : Real.sqrt (2 * Real.log (2 * J)) ≤ 2 * Real.sqrt (Real.log J) := by
    rw [show (2 : ℝ) * Real.sqrt (Real.log J) = Real.sqrt (4 * Real.log J) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    rw [Real.log_mul (by norm_num) (by positivity)]
    have : Real.log 2 ≤ Real.log J := Real.log_le_log (by norm_num) (by exact_mod_cast hJ)
    linarith
  rcases hM0.eq_or_lt with hM0' | hMpos
  · -- all coefficients vanish
    have ha : ∀ j i, a j i = 0 := by
      intro j i
      have h1 : Real.sqrt (∑ i, a j i ^ 2) = 0 :=
        le_antisymm (hM0' ▸ le_sup' (fun j => Real.sqrt (∑ i, a j i ^ 2)) (mem_univ j))
          (Real.sqrt_nonneg _)
      rw [Real.sqrt_eq_zero (sum_nonneg fun i _ => sq_nonneg _)] at h1
      have := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a j i))).1 h1 i (mem_univ i)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    have hm : ∀ s, m s = 0 := fun s => by
      simp only [m, ha, zero_mul, sum_const_zero, abs_zero, sup'_const]
    have : radAvg m = 0 := by rw [show m = fun _ => 0 from funext hm]; exact radAvg_const 0
    simp only [m] at this
    rw [this, ← hM0', mul_zero]
  · set C := M / Real.sqrt (2 * Real.log (2 * J)) with hC
    have hC0 : 0 < C := by positivity
    have hC2 : M ^ 2 / (2 * C ^ 2) = Real.log (2 * J) := by
      rw [hC, div_pow, Real.sq_sqrt (by positivity)]
      field_simp
    -- `exp(E m / C) ≤ (2J)²`
    have hjen : exp (radAvg m / C) ≤ radAvg (fun s => exp (m s / C)) := by
      have hw : ∑ _s : ι → Bool, ((2 : ℝ) ^ Fintype.card ι)⁻¹ = 1 := by
        rw [sum_const, card_univ, nsmul_eq_mul, rad_card, mul_inv_cancel₀ (by positivity)]
      have := convexOn_exp.map_sum_le (t := univ) (w := fun _ => ((2 : ℝ) ^ Fintype.card ι)⁻¹)
        (p := fun s => m s / C) (fun _ _ => by positivity) hw (fun _ _ => Set.mem_univ _)
      simp only [smul_eq_mul] at this
      rw [← mul_sum, ← mul_sum] at this
      simp only [radAvg]
      convert this using 2
      rw [mul_sum, mul_sum, sum_div]
      exact sum_congr rfl fun s _ => by ring
    have hpt : ∀ s, exp (m s / C) ≤ ∑ j, (exp (∑ i, (a j i / C) * radSign (s i)) +
        exp (∑ i, (-(a j i / C)) * radSign (s i))) := by
      intro s
      obtain ⟨j0, -, hj0⟩ := exists_mem_eq_sup' hne (fun j => |∑ i, a j i * radSign (s i)|)
      simp only [m, hj0]
      refine le_trans ?_ (single_le_sum (f := fun j => exp (∑ i, (a j i / C) * radSign (s i)) +
        exp (∑ i, (-(a j i / C)) * radSign (s i))) (fun j _ => by positivity) (mem_univ j0))
      set S := ∑ i, a j0 i * radSign (s i)
      have h1 : ∑ i, (a j0 i / C) * radSign (s i) = S / C := by
        simp only [S, sum_div]; exact sum_congr rfl fun i _ => by ring
      have h2 : ∑ i, (-(a j0 i / C)) * radSign (s i) = -(S / C) := by
        simp only [S, sum_div, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
      rw [h1, h2]
      rcases abs_cases S with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h]; linarith [exp_pos (-(S / C))]
      · rw [h, neg_div]; linarith [exp_pos (S / C)]
    have hbound : ∀ j, exp ((∑ i, (a j i / C) ^ 2) / 2) ≤ 2 * J := by
      intro j
      have hj : Real.sqrt (∑ i, a j i ^ 2) ≤ M := le_sup' (fun j => Real.sqrt (∑ i, a j i ^ 2))
        (mem_univ j)
      have hj2 : ∑ i, a j i ^ 2 ≤ M ^ 2 := by
        have := Real.sq_sqrt (sum_nonneg (s := univ) fun i _ => sq_nonneg (a j i))
        rw [← this]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hj 2
      have : (∑ i, (a j i / C) ^ 2) / 2 ≤ Real.log (2 * J) := by
        rw [← hC2]
        simp only [div_pow, ← sum_div]
        rw [div_div, mul_comm (C ^ 2) 2]
        exact div_le_div_of_nonneg_right hj2 (by positivity)
      calc exp ((∑ i, (a j i / C) ^ 2) / 2) ≤ exp (Real.log (2 * J)) := exp_le_exp.mpr this
        _ = 2 * J := exp_log (by positivity)
    have hE : radAvg (fun s => exp (m s / C)) ≤ (2 * J) ^ 2 := by
      calc radAvg (fun s => exp (m s / C))
          ≤ radAvg (fun s => ∑ j, (exp (∑ i, (a j i / C) * radSign (s i)) +
              exp (∑ i, (-(a j i / C)) * radSign (s i)))) := radAvg_mono hpt
        _ = ∑ j, (radAvg (fun s => exp (∑ i, (a j i / C) * radSign (s i))) +
              radAvg (fun s => exp (∑ i, (-(a j i / C)) * radSign (s i)))) := by
            rw [radAvg_sum]; exact sum_congr rfl fun j _ => radAvg_add _ _
        _ ≤ ∑ _j : Fin J, ((2 : ℝ) * J + 2 * J) := by
            refine sum_le_sum fun j _ => add_le_add ?_ ?_
            · exact (radAvg_exp_le _).trans (hbound j)
            · refine (radAvg_exp_le _).trans (le_of_eq_of_le ?_ (hbound j))
              congr 2; exact sum_congr rfl fun i _ => by ring
        _ = (2 * J) ^ 2 := by simp; ring
    have hlog : radAvg m / C ≤ 2 * Real.log (2 * J) := by
      have := (hjen.trans hE)
      rw [← Real.log_le_log_iff (exp_pos _) (by positivity), Real.log_exp,
        Real.log_pow] at this
      simpa using this
    rw [div_le_iff₀ hC0] at hlog
    calc radAvg m ≤ 2 * Real.log (2 * J) * C := hlog
      _ = Real.sqrt (2 * Real.log (2 * J)) * M := by
          set t := Real.sqrt (2 * Real.log (2 * J)) with ht
          have ht2 : t ^ 2 = 2 * Real.log (2 * J) := Real.sq_sqrt (by positivity)
          have ht0 : 0 < t := Real.sqrt_pos.mpr (by positivity)
          rw [hC, ← ht2]
          field_simp
      _ ≤ 2 * Real.sqrt (Real.log J) * M := mul_le_mul_of_nonneg_right hfinal hM0

end Econometrics.Inequalities

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Rademacher law and the inequalities for Rademacher variables

Hansen (2022), Appendix B.4, pp. 983–984: the Rademacher law `P[ε = 1] = P[ε = -1] = 1/2`, and
(B.43), (B.45), (B.46) for independent Rademacher random variables.

* `rademacher = ½(δ₁ + δ₋₁)` is a probability measure (`rademacher_isProbabilityMeasure`) with
  `P[ε = ±1] = 1/2` (`rademacher_singleton_one`, `rademacher_singleton_neg_one`),
  `E f(ε) = (f(1) + f(-1))/2` (`rademacher_integral`) and moment generating function
  `cosh t` (`rademacher_mgf`).
* For independent Rademacher `εᵢ`, `E f(ε) = 2⁻ⁿ ∑_{s ∈ {±1}ⁿ} f(s)` for every `f`
  (`rademacher_integral_eq_radAvg`); independent Rademacher variables exist
  (`rademacher_pi_instance`).
* Hence the exponential inequality (`eq_B_43`), Khintchine's inequality (`eq_B_45`) and the
  maximal Khintchine inequality (`eq_B_46`) for random variables, from their sign-average forms
  in `EMFInequalities.Rademacher`.
-/

namespace Econometrics.Inequalities

open MeasureTheory ProbabilityTheory Real Finset

/-- Hansen, §B.4, p. 983: the **Rademacher law** `P[ε = 1] = P[ε = -1] = 1/2`, as the measure
`½(δ₁ + δ₋₁)` on `ℝ`. -/
noncomputable def rademacher : Measure ℝ :=
  (2 : ENNReal)⁻¹ • (Measure.dirac 1 + Measure.dirac (-1))

/-- The Rademacher law of a measurable set. -/
theorem rademacher_apply {S : Set ℝ} (hS : MeasurableSet S) :
    rademacher S = (2 : ENNReal)⁻¹ * (S.indicator 1 1 + S.indicator 1 (-1)) := by
  simp [rademacher, Measure.dirac_apply' _ hS, mul_add]

/-- The Rademacher law is a probability measure. -/
theorem rademacher_isProbabilityMeasure : IsProbabilityMeasure rademacher := by
  constructor
  rw [rademacher_apply MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- `P[ε = 1] = 1/2`. -/
theorem rademacher_singleton_one : rademacher {1} = (2 : ENNReal)⁻¹ := by
  rw [rademacher_apply (measurableSet_singleton 1)]
  simp [Set.indicator_apply]
  norm_num

/-- `P[ε = -1] = 1/2`. -/
theorem rademacher_singleton_neg_one : rademacher {-1} = (2 : ENNReal)⁻¹ := by
  rw [rademacher_apply (measurableSet_singleton (-1))]
  simp [Set.indicator_apply]
  norm_num

/-- A Rademacher variable takes only the values `±1`. -/
theorem rademacher_compl : rademacher {x | ¬(x = 1 ∨ x = -1)} = 0 := by
  have hS : MeasurableSet {x : ℝ | ¬(x = 1 ∨ x = -1)} :=
    ((measurableSet_singleton 1).union (measurableSet_singleton (-1))).compl
  rw [rademacher_apply hS]
  simp

/-- `E f(ε) = (f(1) + f(-1))/2` for a Rademacher `ε`. -/
theorem rademacher_integral (f : ℝ → ℝ) :
    ∫ x, f x ∂rademacher = (f 1 + f (-1)) / 2 := by
  rw [rademacher, integral_smul_measure, integral_add_measure
    (integrable_dirac enorm_lt_top) (integrable_dirac enorm_lt_top), integral_dirac,
    integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- The moment generating function of the Rademacher law is `cosh t`. -/
theorem rademacher_mgf (t : ℝ) : mgf id rademacher t = cosh t := by
  rw [mgf, rademacher_integral, cosh_eq]
  simp only [id, mul_one, mul_neg]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For independent Rademacher variables `ε = (ε₁, …, εₙ)`,
`E f(ε) = 2⁻ⁿ ∑_{s ∈ {±1}ⁿ} f(s)` for every `f : ℝⁿ → ℝ`: the vector `ε` is uniform on the sign
vectors. -/
theorem rademacher_integral_eq_radAvg {ε : ι → Ω → ℝ} (hε : iIndepFun ε μ)
    (hm : ∀ i, Measurable (ε i)) (hlaw : ∀ i, HasLaw (ε i) rademacher μ)
    (f : (ι → ℝ) → ℝ) :
    ∫ ω, f (fun i => ε i ω) ∂μ = radAvg (fun s => f (fun i => radSign (s i))) := by
  have := hε.isProbabilityMeasure
  set A : (ι → Bool) → Set Ω := fun s => ⋂ i, ε i ⁻¹' {radSign (s i)} with hA
  have hAm : ∀ s, MeasurableSet (A s) := fun s =>
    MeasurableSet.iInter fun i => hm i (measurableSet_singleton _)
  have hpt1 : ∀ i (c : ℝ), μ (ε i ⁻¹' {c}) = rademacher {c} := fun i c => by
    rw [← (hlaw i).map_eq, Measure.map_apply (hm i) (measurableSet_singleton c)]
  have hhalf : ∀ b : Bool, rademacher {radSign b} = (2 : ENNReal)⁻¹ := fun b => by
    cases b
    · simpa [radSign] using rademacher_singleton_neg_one
    · simpa [radSign] using rademacher_singleton_one
  have hμA : ∀ s, μ.real (A s) = ((2 : ℝ) ^ Fintype.card ι)⁻¹ := fun s => by
    rw [measureReal_def, hA, hε.meas_iInter fun i => ⟨{radSign (s i)},
      measurableSet_singleton _, rfl⟩]
    simp only [hpt1, hhalf, prod_const, card_univ, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, inv_pow]
  -- almost surely every `εᵢ = ±1`
  have hae : ∀ᵐ ω ∂μ, ∀ i, ε i ω = 1 ∨ ε i ω = -1 := by
    rw [ae_all_iff]
    intro i
    have hS : MeasurableSet {x : ℝ | ¬(x = 1 ∨ x = -1)} :=
      ((measurableSet_singleton 1).union (measurableSet_singleton (-1))).compl
    rw [ae_iff]
    have := Measure.map_apply (μ := μ) (hm i) hS
    rw [(hlaw i).map_eq, rademacher_compl] at this
    exact this.symm
  have hrep : ∀ᵐ ω ∂μ, f (fun i => ε i ω) =
      ∑ s, f (fun i => radSign (s i)) * (A s).indicator 1 ω := by
    filter_upwards [hae] with ω hω
    set s0 : ι → Bool := fun i => decide (ε i ω = 1)
    have hs0 : ∀ i, radSign (s0 i) = ε i ω := fun i => by
      rcases hω i with h | h
      · simp [s0, radSign, h]
      · simp [s0, radSign, h]; norm_num
    have hmem : ∀ s, ω ∈ A s ↔ s = s0 := fun s => by
      simp only [hA, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        funext i
        simp only [s0, h i]
        cases s i <;> norm_num [radSign]
      · rintro rfl i
        exact (hs0 i).symm
    rw [sum_eq_single s0]
    · rw [Set.indicator_of_mem ((hmem s0).mpr rfl), Pi.one_apply, mul_one]
      congr 1; funext i; exact (hs0 i).symm
    · intro s _ hs
      rw [Set.indicator_of_notMem (fun h => hs ((hmem s).mp h)), mul_zero]
    · intro h; exact absurd (mem_univ s0) h
  rw [integral_congr_ae hrep, integral_finsetSum _ fun s _ =>
    ((integrable_const 1).indicator (hAm s)).const_mul _]
  simp only [integral_const_mul, integral_indicator_one (hAm _), hμA, radAvg, mul_sum]
  exact sum_congr rfl fun s _ => mul_comm _ _

omit [DecidableEq ι] in
/-- Independent Rademacher variables exist: the coordinates under the product of Rademacher
laws. -/
theorem rademacher_pi_instance :
    iIndepFun (fun i (x : ι → ℝ) => x i) (Measure.pi fun _ : ι => rademacher) ∧
      ∀ i, HasLaw (fun x : ι → ℝ => x i) rademacher (Measure.pi fun _ : ι => rademacher) := by
  have := rademacher_isProbabilityMeasure
  refine ⟨?_, fun i => ⟨(measurable_pi_apply i).aemeasurable, ?_⟩⟩
  · exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  · exact (measurePreserving_eval (fun _ : ι => rademacher) i).map_eq

omit [DecidableEq ι] in
/-- Hansen, (B.43), p. 983, **exponential inequality**: for independent Rademacher `εᵢ` and any
constants `aᵢ`, `E exp(∑ aᵢεᵢ) ≤ exp(∑ aᵢ²/2)`. -/
theorem eq_B_43 {ε : ι → Ω → ℝ} (hε : iIndepFun ε μ) (hm : ∀ i, Measurable (ε i))
    (hlaw : ∀ i, HasLaw (ε i) rademacher μ) (a : ι → ℝ) :
    ∫ ω, exp (∑ i, a i * ε i ω) ∂μ ≤ exp ((∑ i, a i ^ 2) / 2) := by
  classical
  rw [rademacher_integral_eq_radAvg hε hm hlaw (fun x => exp (∑ i, a i * x i))]
  exact radAvg_exp_le a

omit [DecidableEq ι] in
/-- Hansen, (B.45), p. 984, **Khintchine's inequality**: for independent Rademacher `εᵢ`, any
`r > 0` and real `aᵢ`, `E|∑ aᵢεᵢ|^r ≤ K_r (∑ aᵢ²)^{r/2}`, with `K_r = 1` for `r ≤ 2` and the
explicit `K_r = 2(r/e)^{r/2}` for `r > 2` (`khintchineConst`; departure from the book's
`2^{r/2}Γ((r+1)/2)/π^{1/2}`, see docs/corrections.md). -/
theorem eq_B_45 {ε : ι → Ω → ℝ} (hε : iIndepFun ε μ) (hm : ∀ i, Measurable (ε i))
    (hlaw : ∀ i, HasLaw (ε i) rademacher μ) (a : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ ω, |∑ i, a i * ε i ω| ^ r ∂μ ≤ khintchineConst r * (∑ i, a i ^ 2) ^ (r / 2) := by
  classical
  rw [rademacher_integral_eq_radAvg hε hm hlaw (fun x => |∑ i, a i * x i| ^ r)]
  exact radAvg_khintchine a hr

omit [DecidableEq ι] in
/-- Hansen, (B.45), p. 984, the case `r ≤ 2` with the book's constant `K_r = 1`. -/
theorem eq_B_45_le_two {ε : ι → Ω → ℝ} (hε : iIndepFun ε μ) (hm : ∀ i, Measurable (ε i))
    (hlaw : ∀ i, HasLaw (ε i) rademacher μ) (a : ι → ℝ) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) :
    ∫ ω, |∑ i, a i * ε i ω| ^ r ∂μ ≤ (∑ i, a i ^ 2) ^ (r / 2) := by
  classical
  have h := eq_B_45 hε hm hlaw a hr
  simpa [khintchineConst, hr2] using h

omit [DecidableEq ι] in
/-- Hansen, (B.46), p. 984, **maximal Khintchine inequality**: for independent Rademacher `εᵢ`,
`J ≥ 2` and real `aⱼᵢ`, `E maxⱼ |∑ᵢ aⱼᵢεᵢ| ≤ 2(log J)^{1/2} maxⱼ (∑ᵢ aⱼᵢ²)^{1/2}`. -/
theorem eq_B_46 {ε : ι → Ω → ℝ} (hε : iIndepFun ε μ) (hm : ∀ i, Measurable (ε i))
    (hlaw : ∀ i, HasLaw (ε i) rademacher μ) {J : ℕ} (hJ : 2 ≤ J) (a : Fin J → ι → ℝ) :
    ∫ ω, univ.sup' (rad_fin_nonempty hJ) (fun j => |∑ i, a j i * ε i ω|) ∂μ ≤
      2 * Real.sqrt (Real.log J) *
        univ.sup' (rad_fin_nonempty hJ) (fun j => Real.sqrt (∑ i, a j i ^ 2)) := by
  classical
  rw [rademacher_integral_eq_radAvg hε hm hlaw
    (fun x => univ.sup' (rad_fin_nonempty hJ) (fun j => |∑ i, a j i * x i|))]
  exact radAvg_max_khintchine hJ a

end Econometrics.Inequalities

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Bernstein's inequality

Hansen (2022), (B.40)–(B.41), p. 983, with the proofs of §B.5, pp. 989–990.

For independent, mean-zero `Xᵢ` with `|Xᵢ| ≤ M` and `∑ E Xᵢ² ≤ σ²`:

* the one-sided bound (B.54) `P[∑ Xᵢ ≥ ε] ≤ exp(-ε²/(4σ² + 4Mε))` (`bernstein_upper`),
  by Chernoff's bound with `t = ε/(2σ² + 2Mε)` as in the book;
* the two-sided bound (B.40) `P[|∑ Xᵢ| > ε] ≤ 2 exp(-ε²/(4σ² + 4Mε))` (`eq_B_40`), adding
  (B.58) for `-Xᵢ`;
* for independent random vectors with coordinates bounded by `M` and
  `maxⱼ ∑ᵢ E Xⱼᵢ² ≤ σ²`, (B.41) `P[‖∑ Xᵢ‖ > ε] ≤ 2m exp(-ε²/(4m²σ² + 4mMε))` (`eq_B_41`), by
  (B.9), Boole and (B.40) as in the book.

The book takes `σ² = ∑ E Xᵢ²` (scalar) and `σ² = maxⱼ ∑ᵢ E Xⱼᵢ²` (vector); the statements here
allow any upper bound `σ²`, which contains the book's case. The moment generating function step
uses `e^y ≤ 1 + y + y²` for `|y| ≤ 1` (here `|tXᵢ| ≤ tM ≤ 1/2`) instead of the book's power
series bound (B.55)–(B.56); it gives the same `E exp(tXᵢ) ≤ exp(σᵢ²εt/(2σ²))`.

The book's proof of (B.40) ends with `exp(-ε²/(4σ² + 4Mε/3))`; with its own choice of `t` the
value is `exp(-ε²/(4σ² + 4Mε))`, as (B.54) and (B.40) state (docs/corrections.md).
-/

namespace Econometrics.Inequalities

open MeasureTheory ProbabilityTheory Real Finset Econometrics.MatrixAlgebra

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {ι : Type*} [Fintype ι]

/-- `e^y ≤ 1 + y + y²` for `|y| ≤ 1`. -/
theorem bernstein_exp_le {y : ℝ} (hy : |y| ≤ 1) : exp y ≤ 1 + y + y ^ 2 := by
  have h := abs_exp_sub_one_sub_id_le hy
  linarith [le_abs_self (exp y - 1 - y)]

/-- Hansen, (B.54), p. 989: for independent, mean-zero `Xᵢ` with `|Xᵢ| ≤ M` and
`∑ E Xᵢ² ≤ σ²`, `P[∑ Xᵢ ≥ ε] ≤ exp(-ε²/(4σ² + 4Mε))` for `ε > 0`. -/
theorem bernstein_upper {X : ι → Ω → ℝ} (hX : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ M)
    {σ2 : ℝ} (hσ : ∑ i, ∫ ω, X i ω ^ 2 ∂μ ≤ σ2) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ ∑ i, X i ω} ≤ exp (-(ε ^ 2 / (4 * σ2 + 4 * M * ε))) := by
  have := hX.isProbabilityMeasure
  have hsq0 : ∀ i, 0 ≤ ∫ ω, X i ω ^ 2 ∂μ := fun i => integral_nonneg fun ω => sq_nonneg _
  have hσ0 : 0 ≤ σ2 := (sum_nonneg fun i _ => hsq0 i).trans hσ
  set D := 2 * σ2 + 2 * M * ε with hD
  rcases (show 0 ≤ D by positivity).eq_or_lt with hD0 | hDpos
  · -- degenerate case `σ² = M = 0`: the bound is `1`
    have : 4 * σ2 + 4 * M * ε = 0 := by linarith
    rw [this, div_zero, neg_zero, exp_zero]
    exact measureReal_le_one
  set t := ε / D with ht
  have ht0 : 0 < t := div_pos hε hDpos
  have htD : t * D = ε := by rw [ht]; field_simp
  have htM : t * M ≤ 1 / 2 := by
    rcases hM0.eq_or_lt with h | h
    · rw [← h, mul_zero]; norm_num
    · rw [ht, div_mul_eq_mul_div, div_le_iff₀ hDpos]; nlinarith
  have htσ : 2 * t * σ2 ≤ ε := by
    calc 2 * t * σ2 ≤ t * D := by
          rw [hD]; nlinarith [mul_nonneg (mul_nonneg ht0.le hM0) hε.le]
      _ = ε := htD
  -- integrability of the bounded variables
  have hbdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M := fun i => by simpa using hM i
  have hXi : ∀ i, Integrable (X i) μ := fun i =>
    Integrable.of_bound (hXm i).aestronglyMeasurable M (hbdd i)
  have hX2 : ∀ i, Integrable (fun ω => X i ω ^ 2) μ := fun i =>
    Integrable.of_bound ((hXm i).pow_const 2).aestronglyMeasurable (M ^ 2) (by
      filter_upwards [hM i] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
  have hexp : ∀ i, Integrable (fun ω => exp (t * X i ω)) μ := fun i =>
    Integrable.of_bound ((measurable_const.mul (hXm i)).exp).aestronglyMeasurable (exp (t * M))
      (by
        filter_upwards [hM i] with ω hω
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) ht0.le)
  -- the moment generating function of each summand
  have hmgf : ∀ i, mgf (X i) μ t ≤ exp (t ^ 2 * ∫ ω, X i ω ^ 2 ∂μ) := by
    intro i
    have hpt : ∀ᵐ ω ∂μ, exp (t * X i ω) ≤ 1 + t * X i ω + t ^ 2 * X i ω ^ 2 := by
      filter_upwards [hM i] with ω hω
      have : |t * X i ω| ≤ 1 := by
        rw [abs_mul, abs_of_pos ht0]
        nlinarith [abs_nonneg (X i ω)]
      have := bernstein_exp_le this
      nlinarith
    calc mgf (X i) μ t = ∫ ω, exp (t * X i ω) ∂μ := rfl
      _ ≤ ∫ ω, (1 + t * X i ω + t ^ 2 * X i ω ^ 2) ∂μ :=
          integral_mono_ae (hexp i) (((integrable_const 1).add ((hXi i).const_mul t)).add
            ((hX2 i).const_mul _)) hpt
      _ = 1 + t ^ 2 * ∫ ω, X i ω ^ 2 ∂μ := by
          have e1 : ∫ ω, (1 + t * X i ω + t ^ 2 * X i ω ^ 2) ∂μ =
              ∫ ω, (1 + t * X i ω) ∂μ + ∫ ω, t ^ 2 * X i ω ^ 2 ∂μ :=
            integral_add ((integrable_const 1).add ((hXi i).const_mul t)) ((hX2 i).const_mul _)
          have e2 : ∫ ω, (1 + t * X i ω) ∂μ = ∫ _ω, (1 : ℝ) ∂μ + ∫ ω, t * X i ω ∂μ :=
            integral_add (integrable_const 1) ((hXi i).const_mul t)
          rw [e1, e2, integral_const_mul, integral_const_mul, hX0]
          simp
      _ ≤ exp (t ^ 2 * ∫ ω, X i ω ^ 2 ∂μ) := by
          linarith [add_one_le_exp (t ^ 2 * ∫ ω, X i ω ^ 2 ∂μ)]
  have hsum_mgf : mgf (∑ i, X i) μ t ≤ exp (t ^ 2 * σ2) := by
    rw [hX.mgf_sum hXm]
    calc ∏ i, mgf (X i) μ t ≤ ∏ i, exp (t ^ 2 * ∫ ω, X i ω ^ 2 ∂μ) :=
          prod_le_prod₀ (fun i _ => mgf_nonneg) (fun i _ => hmgf i)
      _ = exp (t ^ 2 * ∑ i, ∫ ω, X i ω ^ 2 ∂μ) := by rw [← exp_sum, mul_sum]
      _ ≤ exp (t ^ 2 * σ2) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hσ (sq_nonneg _))
  have hch := measure_ge_le_exp_mul_mgf (μ := μ) (X := ∑ i, X i) ε ht0.le (by
    simpa only [Finset.sum_apply] using hX.integrable_exp_mul_sum hXm (s := univ)
      (fun i _ => hexp i))
  have hset : {ω | ε ≤ (∑ i, X i) ω} = {ω | ε ≤ ∑ i, X i ω} := by
    ext ω; simp [Finset.sum_apply]
  rw [hset] at hch
  refine hch.trans ?_
  calc exp (-t * ε) * mgf (∑ i, X i) μ t ≤ exp (-t * ε) * exp (t ^ 2 * σ2) :=
        mul_le_mul_of_nonneg_left hsum_mgf (exp_pos _).le
    _ = exp (-t * ε + t ^ 2 * σ2) := by rw [← exp_add]
    _ ≤ exp (-(ε ^ 2 / (4 * σ2 + 4 * M * ε))) := by
        apply exp_le_exp.mpr
        have h4 : 4 * σ2 + 4 * M * ε = 2 * D := by rw [hD]; ring
        have : ε ^ 2 / (4 * σ2 + 4 * M * ε) = t * ε / 2 := by
          rw [h4, ht]; field_simp
        rw [this]
        nlinarith

/-- Hansen, (B.40), p. 983, **Bernstein's inequality**: for independent `Xᵢ` with `E Xᵢ = 0`,
`|Xᵢ| ≤ M < ∞` and `σ² ≥ ∑ E Xᵢ²` (the book: `σ² = ∑ E Xᵢ²`), for all `ε > 0`,
`P[|∑ Xᵢ| > ε] ≤ 2 exp(-ε²/(4σ² + 4Mε))`. -/
theorem eq_B_40 {X : ι → Ω → ℝ} (hX : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0) {M : ℝ} (hM : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ M)
    {σ2 : ℝ} (hσ : ∑ i, ∫ ω, X i ω ^ 2 ∂μ ≤ σ2) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε < |∑ i, X i ω|} ≤ 2 * exp (-(ε ^ 2 / (4 * σ2 + 4 * M * ε))) := by
  have := hX.isProbabilityMeasure
  by_cases hM0 : 0 ≤ M
  · have h1 := bernstein_upper hX hXm hX0 hM0 hM hσ hε
    have hY : iIndepFun (fun i ω => -X i ω) μ :=
      hX.comp (fun _ x => -x) (fun _ => measurable_neg)
    have h2 := bernstein_upper hY (fun i => (hXm i).neg) (fun i => by rw [integral_neg, hX0,
      neg_zero]) hM0 (fun i => by simpa using hM i) (by simpa using hσ) hε
    have hsub : {ω | ε < |∑ i, X i ω|} ⊆ {ω | ε ≤ ∑ i, X i ω} ∪ {ω | ε ≤ ∑ i, -X i ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union, sum_neg_distrib] at hω ⊢
      rcases le_abs'.mp hω.le with h | h
      · right; linarith
      · left; exact h
    calc μ.real {ω | ε < |∑ i, X i ω|}
        ≤ μ.real ({ω | ε ≤ ∑ i, X i ω} ∪ {ω | ε ≤ ∑ i, -X i ω}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ μ.real {ω | ε ≤ ∑ i, X i ω} + μ.real {ω | ε ≤ ∑ i, -X i ω} := measureReal_union_le _ _
      _ ≤ _ := by linarith
  · -- `M < 0` is only possible with no summands
    push Not at hM0
    have hι : IsEmpty ι := by
      refine ⟨fun i => ?_⟩
      obtain ⟨ω, hω⟩ := (hM i).exists
      linarith [abs_nonneg (X i ω)]
    have : {ω | ε < |∑ i, X i ω|} = ∅ := by
      ext ω; simp [Finset.univ_eq_empty, not_lt.mpr hε.le]
    rw [this, measureReal_empty]
    positivity

/-- Hansen, (B.41), p. 983, **Bernstein's inequality for vectors**: for independent random
vectors `Xᵢ = (X₁ᵢ, …, Xₘᵢ)'` with `E Xᵢ = 0`, `|Xⱼᵢ| ≤ M < ∞` and `σ² ≥ maxⱼ ∑ᵢ E Xⱼᵢ²`, for all
`ε > 0`, `P[‖∑ Xᵢ‖ > ε] ≤ 2m exp(-ε²/(4m²σ² + 4mMε))`. -/
theorem eq_B_41 {m : ℕ} (hm : 0 < m) {X : ι → Ω → Fin m → ℝ} (hX : iIndepFun X μ)
    (hXm : ∀ i, Measurable (X i)) (hX0 : ∀ i j, ∫ ω, X i ω j ∂μ = 0) {M : ℝ}
    (hM : ∀ i j, ∀ᵐ ω ∂μ, |X i ω j| ≤ M) {σ2 : ℝ}
    (hσ : ∀ j, ∑ i, ∫ ω, X i ω j ^ 2 ∂μ ≤ σ2) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε < vnorm (∑ i, X i ω)} ≤
      2 * m * exp (-(ε ^ 2 / (4 * m ^ 2 * σ2 + 4 * m * M * ε))) := by
  have := hX.isProbabilityMeasure
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hcomp : ∀ j : Fin m, iIndepFun (fun i ω => X i ω j) μ := fun j =>
    hX.comp (fun _ x => x j) (fun _ => measurable_pi_apply j)
  have hsub : {ω | ε < vnorm (∑ i, X i ω)} ⊆ ⋃ j ∈ (univ : Finset (Fin m)),
      {ω | ε / m < |∑ i, X i ω j|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_univ, exists_true_left] at hω ⊢
    by_contra hcon
    push Not at hcon
    have h9 := eq_B_9 (∑ i, X i ω)
    have : ∑ j, |(∑ i, X i ω) j| ≤ ∑ _j : Fin m, ε / m := sum_le_sum fun j _ => by
      simpa [Finset.sum_apply] using hcon j
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hmR.ne'] at this
    linarith
  have hj : ∀ j : Fin m, μ.real {ω | ε / m < |∑ i, X i ω j|} ≤
      2 * exp (-(ε ^ 2 / (4 * m ^ 2 * σ2 + 4 * m * M * ε))) := by
    intro j
    have h := eq_B_40 (hcomp j) (fun i => (measurable_pi_apply j).comp (hXm i)) (hX0 · j)
      (hM · j) (hσ j) (div_pos hε hmR)
    refine h.trans (le_of_eq ?_)
    congr 3
    field_simp
  calc μ.real {ω | ε < vnorm (∑ i, X i ω)}
      ≤ μ.real (⋃ j ∈ (univ : Finset (Fin m)), {ω | ε / m < |∑ i, X i ω j|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ j ∈ (univ : Finset (Fin m)), μ.real {ω | ε / m < |∑ i, X i ω j|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j : Fin m, 2 * exp (-(ε ^ 2 / (4 * m ^ 2 * σ2 + 4 * m * M * ε))) :=
        sum_le_sum fun j _ => hj j
    _ = 2 * m * exp (-(ε ^ 2 / (4 * m ^ 2 * σ2 + 4 * m * M * ε))) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Hansen, proof of (B.40), p. 990: with `t = ε/(2σ² + 2Mε)`, `εt/2 = ε²/(4σ² + 4Mε)`, the
exponent of (B.54). -/
theorem bernstein_exponent (σ2 M ε : ℝ) :
    ε * (ε / (2 * σ2 + 2 * M * ε)) / 2 = ε ^ 2 / (4 * σ2 + 4 * M * ε) := by
  have h4 : 4 * σ2 + 4 * M * ε = 2 * (2 * σ2 + 2 * M * ε) := by ring
  rw [h4, mul_div_assoc', div_div, sq, mul_comm (2 * σ2 + 2 * M * ε) 2]

/-- Hansen, proof of (B.40), p. 990, as printed: `exp(-εt/2) = exp(-ε²/(4σ² + 4Mε/3))` is false;
at `σ² = M = ε = 1` the exponents are `1/8` and `3/16`. -/
theorem bernstein_printed_false : ¬ ∀ σ2 M ε : ℝ, 0 < σ2 → 0 < M → 0 < ε →
    ε * (ε / (2 * σ2 + 2 * M * ε)) / 2 = ε ^ 2 / (4 * σ2 + 4 * M * ε / 3) := by
  intro h
  have := h 1 1 1 one_pos one_pos one_pos
  norm_num at this

end Econometrics.Inequalities

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Maximal inequalities: Kolmogorov and Billingsley

Hansen (2022), (B.51)–(B.52), p. 985, with the proof of (B.52) on p. 998.

`X₀, X₁, …` are independent, mean-zero, with `E Xᵢ² < ∞`; `S_j = ∑_{i<j} Xᵢ` is the `j`-th partial
sum (the book's `∑_{i=1}^j Xᵢ`). The event `max_{1≤j≤n} |S_j| > c` is written
`∃ j ∈ [1, n], |S_j| > c`.

Both proofs use the first-passage events `A_k = {|S_k| > c, |S_j| ≤ c for j < k}`
(`maximal_firstPassage`), which are disjoint with union `{max_{j≤n} |S_j| > c}`
(`maximal_iUnion_firstPassage`), and the independence of `(X₀, …, X_{k-1})` from
`S_n - S_k = ∑_{k≤i<n} Xᵢ` (`maximal_block_indep`).

* (B.51) **Kolmogorov**: `P[max_{j≤n} |S_j| > ε] ≤ ε⁻² ∑ E Xᵢ²` (`eq_B_51`). The book defers the
  proof to *Probability and Statistics for Economists*; here: `E[S_n² 1_{A_k}] ≥ E[S_k² 1_{A_k}]
  ≥ ε² P[A_k]` (`maximal_sq_indicator_mono`), summed over `k`.
* (B.52) **Billingsley**: for `σₙ² = var[Sₙ]` and `λ > 2√2`,
  `P[max_{i≤n} |S_i| > σₙλ] ≤ 2P[|Sₙ| > σₙλ/2]` (`eq_B_52`), by the book's argument; the case
  `σₙ = 0` (where the book's normalisation `σₙ = 1` is impossible) holds because then every
  `S_i = 0` almost surely.
-/

namespace Econometrics.Inequalities

open MeasureTheory ProbabilityTheory Real Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The truncated sequence `(X₀, …, X_{k-1}, 0, 0, …)`. -/
def maximalTrunc (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℕ → ℝ := fun i => if i < k then X i ω else 0

omit [MeasurableSpace Ω] in
/-- Partial sums `S_j` with `j ≤ k` are functions of the truncated sequence. -/
theorem maximal_sum_trunc (X : ℕ → Ω → ℝ) {j k : ℕ} (hjk : j ≤ k) (ω : Ω) :
    ∑ i ∈ range j, X i ω = ∑ i ∈ range j, maximalTrunc X k ω i := by
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  simp [maximalTrunc, show i < k by omega]

/-- `(X₀, …, X_{k-1})` is independent of `∑_{k≤i<n} Xᵢ`. -/
theorem maximal_block_indep {X : ℕ → Ω → ℝ} (hX : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (k n : ℕ) : IndepFun (maximalTrunc X k) (fun ω => ∑ i ∈ Ico k n, X i ω) μ := by
  have hdis : Disjoint (range k) (Ico k n) := by
    rw [disjoint_left]; intro i hi hi'; simp only [mem_range, mem_Ico] at hi hi'; omega
  have h := hX.indepFun_finset (range k) (Ico k n) hdis hXm
  set g : (range k → ℝ) → (ℕ → ℝ) := fun u i => if h : i ∈ range k then u ⟨i, h⟩ else 0
  have hg : Measurable g := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases hi : i ∈ range k
    · simp only [g, hi, dite_true]; exact measurable_pi_apply _
    · simp only [g, hi, dite_false]; exact measurable_const
  have hψ : Measurable fun v : (Ico k n) → ℝ => ∑ i, v i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have := h.comp hg hψ
  convert this using 1
  · funext ω i
    simp only [maximalTrunc, Function.comp_apply, g, mem_range]
    split_ifs <;> rfl
  · funext ω
    simp only [Function.comp_apply]
    exact (sum_coe_sort (Ico k n) (fun i => X i ω)).symm

/-- The truncated sequence is measurable. -/
theorem maximal_trunc_measurable {X : ℕ → Ω → ℝ} (hXm : ∀ i, Measurable (X i)) (k : ℕ) :
    Measurable (maximalTrunc X k) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases hi : i < k
  · simp only [maximalTrunc, hi, ite_true]; exact hXm i
  · simp only [maximalTrunc, hi, ite_false]; exact measurable_const

/-- The first-passage event `A_k = {|S_k| > c, |S_j| ≤ c for all j < k}`, as a set of
sequences. -/
def maximalFirstPassageSet (c : ℝ) (k : ℕ) : Set (ℕ → ℝ) :=
  {y | c < |∑ i ∈ range k, y i| ∧ ∀ j < k, |∑ i ∈ range j, y i| ≤ c}

/-- The first-passage set is measurable. -/
theorem maximal_firstPassageSet_measurable (c : ℝ) (k : ℕ) :
    MeasurableSet (maximalFirstPassageSet c k) := by
  have hsum : ∀ j, Measurable fun y : ℕ → ℝ => |∑ i ∈ range j, y i| := fun j =>
    continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  have : maximalFirstPassageSet c k = {y | c < |∑ i ∈ range k, y i|} ∩
      ⋂ j ∈ range k, {y | |∑ i ∈ range j, y i| ≤ c} := by
    ext y; simp [maximalFirstPassageSet]
  rw [this]
  exact (measurableSet_lt measurable_const (hsum k)).inter
    (Finset.measurableSet_biInter _ fun j _ => measurableSet_le (hsum j) measurable_const)

/-- The first-passage event `A_k` in `Ω`. -/
def maximalFirstPassage (X : ℕ → Ω → ℝ) (c : ℝ) (k : ℕ) : Set Ω :=
  {ω | c < |∑ i ∈ range k, X i ω| ∧ ∀ j < k, |∑ i ∈ range j, X i ω| ≤ c}

omit [MeasurableSpace Ω] in
/-- `A_k` is the preimage of the first-passage set under the truncated sequence. -/
theorem maximal_firstPassage_eq (X : ℕ → Ω → ℝ) (c : ℝ) (k : ℕ) :
    maximalFirstPassage X c k = maximalTrunc X k ⁻¹' maximalFirstPassageSet c k := by
  ext ω
  simp only [maximalFirstPassage, maximalFirstPassageSet, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [maximal_sum_trunc X le_rfl ω]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => by rw [← maximal_sum_trunc X hj.le ω]; exact h2 j hj⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => by rw [maximal_sum_trunc X hj.le ω]; exact h2 j hj⟩

/-- `A_k` is measurable. -/
theorem maximal_firstPassage_measurable {X : ℕ → Ω → ℝ} (hXm : ∀ i, Measurable (X i)) (c : ℝ)
    (k : ℕ) : MeasurableSet (maximalFirstPassage X c k) := by
  rw [maximal_firstPassage_eq]
  exact maximal_trunc_measurable hXm k (maximal_firstPassageSet_measurable c k)

omit [MeasurableSpace Ω] in
/-- The first-passage events are pairwise disjoint. -/
theorem maximal_firstPassage_disjoint (X : ℕ → Ω → ℝ) (c : ℝ) (s : Finset ℕ) :
    Set.PairwiseDisjoint (↑s) (maximalFirstPassage X c) := by
  intro k _ k' _ hkk'
  refine Set.disjoint_left.mpr fun ω h h' => ?_
  rcases lt_or_gt_of_ne hkk' with hlt | hlt
  · exact absurd (h'.2 k hlt) (not_le.mpr h.1)
  · exact absurd (h.2 k' hlt) (not_le.mpr h'.1)

omit [MeasurableSpace Ω] in
/-- For `c ≥ 0`, `{max_{1≤j≤n} |S_j| > c}` is the union of the first-passage events. -/
theorem maximal_iUnion_firstPassage (X : ℕ → Ω → ℝ) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    {ω | ∃ j ∈ Icc 1 n, c < |∑ i ∈ range j, X i ω|} =
      ⋃ k ∈ Icc 1 n, maximalFirstPassage X c k := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨j, hj, hjc⟩
    classical
    have hex : ∃ j, j ∈ Icc 1 n ∧ c < |∑ i ∈ range j, X i ω| := ⟨j, hj, hjc⟩
    set N := Nat.find hex with hN
    have hNs : N ∈ Icc 1 n ∧ c < |∑ i ∈ range N, X i ω| := Nat.find_spec hex
    refine ⟨N, hNs.1, hNs.2, fun j' hj' => ?_⟩
    by_contra hcon
    rcases Nat.eq_zero_or_pos j' with h0 | hpos
    · subst h0; simp at hcon; linarith
    · have hmem : j' ∈ Icc 1 n := by
        have := hNs.1
        simp only [mem_Icc] at this ⊢; omega
      exact Nat.find_min hex hj' ⟨hmem, not_le.mp hcon⟩
  · rintro ⟨k, hk, hA⟩
    exact ⟨k, hk, hA.1⟩

/-- `∫ S_k² 1_A ≤ ∫ S_n² 1_A` for `k ≤ n` and an event `A` determined by `X₀, …, X_{k-1}`:
`S_n = S_k + R` with `R` independent of `S_k 1_A` and `E R = 0`. -/
theorem maximal_sq_indicator_mono {X : ℕ → Ω → ℝ} (hX : iIndepFun X μ)
    (hXm : ∀ i, Measurable (X i)) (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX2 : ∀ i, MemLp (X i) 2 μ) {k n : ℕ} (hkn : k ≤ n) {B : Set (ℕ → ℝ)}
    (hB : MeasurableSet B) :
    ∫ ω, (maximalTrunc X k ⁻¹' B).indicator (fun ω => (∑ i ∈ range k, X i ω) ^ 2) ω ∂μ ≤
      ∫ ω, (maximalTrunc X k ⁻¹' B).indicator (fun ω => (∑ i ∈ range n, X i ω) ^ 2) ω ∂μ := by
  have := hX.isProbabilityMeasure
  set A := maximalTrunc X k ⁻¹' B with hA
  have hAm : MeasurableSet A := maximal_trunc_measurable hXm k hB
  set Sk : Ω → ℝ := fun ω => ∑ i ∈ range k, X i ω
  set R : Ω → ℝ := fun ω => ∑ i ∈ Ico k n, X i ω
  have hSn : ∀ ω, ∑ i ∈ range n, X i ω = Sk ω + R ω := fun ω => by
    simp only [Sk, R]; rw [sum_range_add_sum_Ico _ hkn]
  have hSk2 : MemLp Sk 2 μ := memLp_finsetSum _ fun i _ => hX2 i
  have hR2 : MemLp R 2 μ := memLp_finsetSum _ fun i _ => hX2 i
  have hSkA2 : MemLp (A.indicator Sk) 2 μ := hSk2.indicator hAm
  have hRA2 : MemLp (A.indicator R) 2 μ := hR2.indicator hAm
  -- the cross term vanishes
  set Φ : (ℕ → ℝ) → ℝ := fun y => B.indicator (fun y => ∑ i ∈ range k, y i) y
  have hΦm : Measurable Φ :=
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).indicator hB
  have hΦ : ∀ ω, Φ (maximalTrunc X k ω) = A.indicator Sk ω := fun ω => by
    by_cases h : maximalTrunc X k ω ∈ B
    · have h' : ω ∈ A := h
      simp only [Φ]
      rw [Set.indicator_of_mem h', Set.indicator_of_mem h]
      exact (maximal_sum_trunc X le_rfl ω).symm
    · have h' : ω ∉ A := h
      simp only [Φ]
      rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]
  have hind : IndepFun (fun ω => A.indicator Sk ω) R μ := by
    have := (maximal_block_indep hX hXm k n).comp hΦm measurable_id
    convert this using 1
    · funext ω; exact (hΦ ω).symm
    · rfl
  have hcross : ∫ ω, A.indicator Sk ω * R ω ∂μ = 0 := by
    have := hind.integral_mul_eq_mul_integral
      ((hSk2.indicator hAm).aestronglyMeasurable) hR2.aestronglyMeasurable
    simp only [Pi.mul_apply] at this
    rw [this]
    have hR0 : ∫ ω, R ω ∂μ = 0 := by
      simp only [R]
      rw [integral_finsetSum _ fun i _ => (hX2 i).integrable one_le_two]
      exact sum_eq_zero fun i _ => hX0 i
    rw [hR0, mul_zero]
  have hint1 : Integrable (fun ω => A.indicator Sk ω * A.indicator Sk ω) μ :=
    mcs_integrable_mul hSkA2 hSkA2
  have hint2 : Integrable (fun ω => A.indicator Sk ω * R ω) μ := mcs_integrable_mul hSkA2 hR2
  have hint3 : Integrable (fun ω => A.indicator R ω * A.indicator R ω) μ :=
    mcs_integrable_mul hRA2 hRA2
  have hpt : ∀ ω, A.indicator (fun ω => (∑ i ∈ range n, X i ω) ^ 2) ω =
      A.indicator Sk ω * A.indicator Sk ω + 2 * (A.indicator Sk ω * R ω) +
        A.indicator R ω * A.indicator R ω := fun ω => by
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, hSn]; ring
    · simp only [Set.indicator_of_notMem hω]; ring
  have hpt' : ∀ ω, A.indicator (fun ω => (∑ i ∈ range k, X i ω) ^ 2) ω =
      A.indicator Sk ω * A.indicator Sk ω := fun ω => by
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, Sk]; ring
    · simp only [Set.indicator_of_notMem hω]; ring
  simp_rw [hpt, hpt']
  rw [integral_add (f := fun ω => A.indicator Sk ω * A.indicator Sk ω +
      2 * (A.indicator Sk ω * R ω)) (hint1.add (hint2.const_mul 2)) hint3,
    integral_add (f := fun ω => A.indicator Sk ω * A.indicator Sk ω) hint1 (hint2.const_mul 2),
    integral_const_mul, hcross, mul_zero, add_zero]
  linarith [integral_nonneg (μ := μ) (f := fun ω => A.indicator R ω * A.indicator R ω)
    fun ω => mul_self_nonneg _]

/-- `E Sₙ² = ∑_{i<n} E Xᵢ²` for independent, mean-zero, square-integrable `Xᵢ`; more generally
for the sum over any finite index set. -/
theorem maximal_sq_sum {X : ℕ → Ω → ℝ} (hX : iIndepFun X μ) (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX2 : ∀ i, MemLp (X i) 2 μ) (s : Finset ℕ) :
    ∫ ω, (∑ i ∈ s, X i ω) ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ := by
  have := hX.isProbabilityMeasure
  have hv := IndepFun.variance_sum (μ := μ) (X := X) (s := s) (fun i _ => hX2 i)
    (fun i _ j _ hij => hX.indepFun hij)
  have hS0 : ∫ ω, (∑ i ∈ s, X i) ω ∂μ = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hX2 i).integrable one_le_two]
    exact sum_eq_zero fun i _ => hX0 i
  rw [variance_of_integral_eq_zero (memLp_finsetSum' _ fun i _ => hX2 i).aemeasurable hS0] at hv
  simp only [Finset.sum_apply] at hv
  rw [hv]
  refine sum_congr rfl fun i _ => ?_
  rw [variance_of_integral_eq_zero (hX2 i).aemeasurable (hX0 i)]

/-- Hansen, (B.51), p. 985, **Kolmogorov's inequality**: for independent `Xᵢ` with `E Xᵢ = 0` and
`E Xᵢ² < ∞`, and `ε > 0`, `P[max_{1≤j≤n} |∑_{i≤j} Xᵢ| > ε] ≤ ε⁻² ∑_{i≤n} E Xᵢ²`. -/
theorem eq_B_51 {X : ℕ → Ω → ℝ} (hX : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0) (hX2 : ∀ i, MemLp (X i) 2 μ) (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    μ.real {ω | ∃ j ∈ Icc 1 n, ε < |∑ i ∈ range j, X i ω|} ≤
      (ε ^ 2)⁻¹ * ∑ i ∈ range n, ∫ ω, X i ω ^ 2 ∂μ := by
  have := hX.isProbabilityMeasure
  set A := maximalFirstPassage X ε with hA
  have hAm : ∀ k, MeasurableSet (A k) := maximal_firstPassage_measurable hXm ε
  have hSn2 : Integrable (fun ω => (∑ i ∈ range n, X i ω) ^ 2) μ := by
    have h := memLp_finsetSum (range n) fun i _ => hX2 i
    simpa [sq] using mcs_integrable_mul h h
  -- `ε² P[A_k] ≤ E[S_n² 1_{A_k}]`
  have hk : ∀ k ∈ Icc 1 n, ε ^ 2 * μ.real (A k) ≤
      ∫ ω in A k, (∑ i ∈ range n, X i ω) ^ 2 ∂μ := by
    intro k hk
    have hkn : k ≤ n := (mem_Icc.mp hk).2
    have hmono := maximal_sq_indicator_mono hX hXm hX0 hX2 hkn
      (maximal_firstPassageSet_measurable ε k)
    rw [← maximal_firstPassage_eq] at hmono
    rw [← integral_indicator (hAm k)]
    refine le_trans ?_ hmono
    rw [integral_indicator (hAm k), mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
      ?_ (hAm k) fun ω hω => ?_
    · have h := memLp_finsetSum (range k) fun i _ => hX2 i
      simpa [sq] using (mcs_integrable_mul h h).integrableOn
    · have h1 : ε < |∑ i ∈ range k, X i ω| := hω.1
      have : ε ^ 2 ≤ |∑ i ∈ range k, X i ω| ^ 2 :=
        pow_le_pow_left₀ hε.le h1.le 2
      simpa [sq_abs] using this
  calc μ.real {ω | ∃ j ∈ Icc 1 n, ε < |∑ i ∈ range j, X i ω|}
      = μ.real (⋃ k ∈ Icc 1 n, A k) := by rw [maximal_iUnion_firstPassage X hε.le]
    _ = ∑ k ∈ Icc 1 n, μ.real (A k) :=
        measureReal_biUnion_finset (maximal_firstPassage_disjoint X ε _) fun k _ => hAm k
    _ = (ε ^ 2)⁻¹ * ∑ k ∈ Icc 1 n, ε ^ 2 * μ.real (A k) := by
        rw [← mul_sum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    _ ≤ (ε ^ 2)⁻¹ * ∑ k ∈ Icc 1 n, ∫ ω in A k, (∑ i ∈ range n, X i ω) ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_left (sum_le_sum hk) (by positivity)
    _ = (ε ^ 2)⁻¹ * ∫ ω in ⋃ k ∈ Icc 1 n, A k, (∑ i ∈ range n, X i ω) ^ 2 ∂μ := by
        rw [integral_biUnion_finset _ (fun k _ => hAm k)
          (maximal_firstPassage_disjoint X ε _) fun k _ => hSn2.integrableOn]
    _ ≤ (ε ^ 2)⁻¹ * ∫ ω, (∑ i ∈ range n, X i ω) ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hSn2
          (Filter.Eventually.of_forall fun ω => sq_nonneg _)) (by positivity)
    _ = (ε ^ 2)⁻¹ * ∑ i ∈ range n, ∫ ω, X i ω ^ 2 ∂μ := by
        rw [maximal_sq_sum hX hX0 hX2]

/-- Hansen, (B.52), p. 985, **Billingsley's inequality** (Billingsley, 1968, Lemma 10.7): for
independent `Xᵢ` with `E Xᵢ = 0` and `E Xᵢ² < ∞`, `Sᵢ = ∑_{j≤i} Xⱼ`, `σₙ² = var[Sₙ]` and
`λ > 2√2`, `P[max_{1≤i≤n} |Sᵢ| > σₙλ] ≤ 2P[|Sₙ| > σₙλ/2]`. Proof as in the book (p. 998), with
the case `σₙ = 0` added. -/
theorem eq_B_52 {X : ℕ → Ω → ℝ} (hX : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0) (hX2 : ∀ i, MemLp (X i) 2 μ) (n : ℕ) {lam : ℝ}
    (hlam : 2 * Real.sqrt 2 < lam) :
    μ.real {ω | ∃ i ∈ Icc 1 n, Real.sqrt (variance (fun ω => ∑ j ∈ range n, X j ω) μ) * lam <
        |∑ j ∈ range i, X j ω|} ≤
      2 * μ.real {ω | Real.sqrt (variance (fun ω => ∑ j ∈ range n, X j ω) μ) * lam / 2 <
        |∑ j ∈ range n, X j ω|} := by
  have := hX.isProbabilityMeasure
  have hint : ∀ s : Finset ℕ, ∫ ω, ∑ i ∈ s, X i ω ∂μ = 0 := fun s => by
    rw [integral_finsetSum _ fun i _ => (hX2 i).integrable one_le_two]
    exact sum_eq_zero fun i _ => hX0 i
  have hvar : ∀ s : Finset ℕ, variance (fun ω => ∑ i ∈ s, X i ω) μ =
      ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ := fun s => by
    rw [variance_of_integral_eq_zero (memLp_finsetSum s fun i _ => hX2 i).aemeasurable (hint s)]
    exact maximal_sq_sum hX hX0 hX2 s
  set V := ∑ i ∈ range n, ∫ ω, X i ω ^ 2 ∂μ with hV
  have hsq0 : ∀ i, 0 ≤ ∫ ω, X i ω ^ 2 ∂μ := fun i => integral_nonneg fun ω => sq_nonneg _
  have hV0 : 0 ≤ V := sum_nonneg fun i _ => hsq0 i
  rw [hvar]
  set σ := Real.sqrt V with hσ
  have hlam0 : 0 < lam := lt_of_le_of_lt (by positivity) hlam
  have hlam2 : 8 < lam ^ 2 := by
    have h8 : (2 * Real.sqrt 2) ^ 2 = 8 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← h8]
    exact pow_lt_pow_left₀ hlam (by positivity) (by norm_num)
  rcases (Real.sqrt_nonneg V).eq_or_lt with hσ0 | hσpos
  · -- `σₙ = 0`: every `Xᵢ` (`i < n`) vanishes almost surely
    rw [← hσ] at hσ0
    have hVz : V = 0 := by
      have := Real.sqrt_eq_zero hV0 |>.mp hσ0.symm
      exact this
    have hXz : ∀ i ∈ range n, ∀ᵐ ω ∂μ, X i ω = 0 := by
      intro i hi
      have h0 : ∫ ω, X i ω ^ 2 ∂μ = 0 :=
        (sum_eq_zero_iff_of_nonneg fun i _ => hsq0 i).mp hVz i hi
      have hsq : Integrable (fun ω => X i ω ^ 2) μ := by
        simpa [sq] using mcs_integrable_mul (hX2 i) (hX2 i)
      have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (X i ω)) hsq).mp h0
      filter_upwards [this] with ω hω
      simpa using hω
    have hall : ∀ᵐ ω ∂μ, ∀ i ∈ range n, X i ω = 0 := by
      rw [ae_all_iff]
      intro i
      by_cases hi : i ∈ range n
      · filter_upwards [hXz i hi] with ω hω
        exact fun _ => hω
      · exact Filter.Eventually.of_forall fun ω h => absurd h hi
    have hnull : μ.real {ω | ∃ i ∈ Icc 1 n, σ * lam < |∑ j ∈ range i, X j ω|} = 0 := by
      rw [measureReal_eq_zero_iff]
      rw [ae_iff] at hall
      refine measure_mono_null (fun ω hω => ?_) hall
      simp only [Set.mem_ofPred_eq] at hω ⊢
      obtain ⟨i, hi, hlt⟩ := hω
      intro hzero
      have : ∑ j ∈ range i, X j ω = 0 := sum_eq_zero fun j hj => hzero j (by
        simp only [mem_range, mem_Icc] at hj hi ⊢; omega)
      rw [this, abs_zero, ← hσ0, zero_mul] at hlt
      exact lt_irrefl 0 hlt
    rw [hnull]
    positivity
  · set c := σ * lam with hc
    have hcpos : 0 < c := mul_pos hσpos hlam0
    set A := maximalFirstPassage X c with hA
    have hAm : ∀ k, MeasurableSet (A k) := maximal_firstPassage_measurable hXm c
    set R : ℕ → Ω → ℝ := fun k ω => ∑ i ∈ Ico k n, X i ω with hR
    set E := {ω | c / 2 < |∑ j ∈ range n, X j ω|}
    -- the event `A ∩ {|Sₙ| ≤ c/2}` forces a large increment after first passage
    have hsub : (⋃ k ∈ Icc 1 n, A k) ⊆ E ∪ ⋃ k ∈ Icc 1 n, (A k ∩ {ω | c / 2 < |R k ω|}) := by
      intro ω hω
      simp only [Set.mem_iUnion, exists_prop] at hω
      obtain ⟨k, hk, hAk⟩ := hω
      by_cases hE : ω ∈ E
      · exact Or.inl hE
      · right
        simp only [Set.mem_iUnion, exists_prop]
        refine ⟨k, hk, hAk, ?_⟩
        simp only [E, Set.mem_ofPred_eq, not_lt] at hE
        have hkn : k ≤ n := (mem_Icc.mp hk).2
        have hsplit : ∑ j ∈ range n, X j ω = ∑ j ∈ range k, X j ω + R k ω := by
          simp only [hR]; rw [sum_range_add_sum_Ico _ hkn]
        have h1 : c < |∑ j ∈ range k, X j ω| := hAk.1
        simp only [Set.mem_ofPred_eq]
        have : |∑ j ∈ range k, X j ω| ≤ |∑ j ∈ range n, X j ω| + |R k ω| := by
          rw [hsplit]
          calc |∑ j ∈ range k, X j ω| = |(∑ j ∈ range k, X j ω + R k ω) + -R k ω| := by ring_nf
            _ ≤ |∑ j ∈ range k, X j ω + R k ω| + |-R k ω| := abs_add_le _ _
            _ = _ := by rw [abs_neg]
        linarith
    -- the increment probability is small
    have hRk : ∀ k ∈ Icc 1 n, μ.real {ω | c / 2 < |R k ω|} ≤ 4 / lam ^ 2 := by
      intro k hk
      have hRm : MemLp (R k) 2 μ := memLp_finsetSum _ fun i _ => hX2 i
      have hch := eq_B_38 hRm (by positivity : 0 < c / 2)
      have hmean : ∫ ω', R k ω' ∂μ = 0 := hint _
      simp only [hmean, sub_zero] at hch
      refine hch.trans ?_
      rw [hvar]
      have hle : ∑ i ∈ Ico k n, ∫ ω, X i ω ^ 2 ∂μ ≤ V := by
        rw [hV]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hsq0 i
        intro i hi; simp only [mem_Ico, mem_range] at hi ⊢; omega
      have hσ2 : σ ^ 2 = V := Real.sq_sqrt hV0
      calc (∑ i ∈ Ico k n, ∫ ω, X i ω ^ 2 ∂μ) / (c / 2) ^ 2 ≤ V / (c / 2) ^ 2 :=
            div_le_div_of_nonneg_right hle (by positivity)
        _ = 4 / lam ^ 2 := by
            have hσne : σ ≠ 0 := hσpos.ne'
            rw [hc, ← hσ2]
            field_simp
            norm_num
    -- independence of the first passage and the increment
    have hmul : ∀ k ∈ Icc 1 n, μ.real (A k ∩ {ω | c / 2 < |R k ω|}) =
        μ.real (A k) * μ.real {ω | c / 2 < |R k ω|} := by
      intro k _
      have hind := maximal_block_indep hX hXm k n
      have hT : MeasurableSet {x : ℝ | c / 2 < |x|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have := hind.measure_inter_preimage_eq_mul _ _ (maximal_firstPassageSet_measurable c k) hT
      have e : {ω | c / 2 < |R k ω|} =
          (fun ω => ∑ i ∈ Ico k n, X i ω) ⁻¹' {x | c / 2 < |x|} := rfl
      rw [hA, maximal_firstPassage_eq, e]
      simp only [measureReal_def]
      rw [← ENNReal.toReal_mul, ← this]
    set PA := μ.real (⋃ k ∈ Icc 1 n, A k)
    have hPA : PA = ∑ k ∈ Icc 1 n, μ.real (A k) :=
      measureReal_biUnion_finset (maximal_firstPassage_disjoint X c _) fun k _ => hAm k
    have hmain : PA ≤ μ.real E + 4 / lam ^ 2 * PA := by
      calc PA ≤ μ.real (E ∪ ⋃ k ∈ Icc 1 n, (A k ∩ {ω | c / 2 < |R k ω|})) :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ μ.real E + μ.real (⋃ k ∈ Icc 1 n, (A k ∩ {ω | c / 2 < |R k ω|})) :=
            measureReal_union_le _ _
        _ ≤ μ.real E + ∑ k ∈ Icc 1 n, μ.real (A k ∩ {ω | c / 2 < |R k ω|}) :=
            add_le_add le_rfl (measureReal_biUnion_finset_le _ _)
        _ ≤ μ.real E + ∑ k ∈ Icc 1 n, μ.real (A k) * (4 / lam ^ 2) := by
            refine add_le_add le_rfl (sum_le_sum fun k hk => ?_)
            rw [hmul k hk]
            exact mul_le_mul_of_nonneg_left (hRk k hk) measureReal_nonneg
        _ = μ.real E + 4 / lam ^ 2 * PA := by rw [hPA, ← sum_mul, mul_comm]
    have hq : 4 / lam ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hPA0 : 0 ≤ PA := measureReal_nonneg
    have hfin : PA ≤ 2 * μ.real E := by nlinarith
    rw [maximal_iUnion_firstPassage X hcpos.le]
    simpa only [hc] using hfin

end Econometrics.Inequalities

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Rosenthal's inequality

Hansen (2022), (B.50), p. 984, with the proof of §B.5, pp. 996–998.

For independent, mean-zero `Xᵢ` with `E Xᵢ² < ∞` and `E|Xᵢ|^r < ∞`, `r > 0`,
`E|∑ Xᵢ|^r ≤ R_r ((∑ E Xᵢ²)^{r/2} + ∑ E|Xᵢ|^r)` with `R_r = 2^{r(r-2)/8} M_r` (`eq_B_50`), as the
book's proof establishes; `M_r = 2^r K_r` is the Marcinkiewicz–Zygmund constant with the
explicit Khintchine constant of this library (`mzConst`).

Write `μ_s = ∑ E|Xᵢ|^s` and `T = ∑ Xᵢ²`. The proof follows the book.

* `0 < r ≤ 2`: Lyapunov (`ros_le_two`).
* `r > 2`: Marcinkiewicz–Zygmund (B.79) reduces to `E T^{r/2}`, and
  `E T^p ≤ c_{p-1}(μ_{2p} + μ₂ E T^{p-1})` (B.80) (`ros_step`), from `T^p = ∑ Xᵢ² T^{p-1}`,
  `c_r` for `T = Xᵢ² + ∑_{j≠i} Xⱼ²` and the independence of `Xᵢ²` and `∑_{j≠i} Xⱼ²`; the base case
  `2 ≤ s ≤ 4` (B.81) by Jensen (`ros_base`); the interpolation `μ₂ μ_{s-2} ≤ μ₂^{s/2} + μ_s`
  (`ros_interp`) by Hölder and the geometric mean inequality; and the recursion (B.82)
  `E T^{s/2} ≤ 2^{s(s-2)/8}(μ_s + μ₂^{s/2})` (`ros_recursion`).

The printed proof writes the `c_r` step as `|Sₙ|^{r/2-1} ≤ c(|Xᵢ|^{r/2} + |∑_{j≠i} Xⱼ|^{r/2-1})`
and `E[Sₙ|Sₙ|^{r/2-1}] = ∑ E[Xᵢ²|Sₙ|^{r-2}]`; with `Sₙ = ∑ Xᵢ²` the terms are `Xᵢ²`, `Xⱼ²`,
`|Xᵢ|^{r-2}` and the exponent is `r/2 - 1` (docs/corrections.md).
-/

namespace Econometrics.Inequalities

open MeasureTheory ProbabilityTheory Real Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {ι : Type*} [Fintype ι]

/-- `|x|^s ≤ 1 + x² + |x|^r` for `0 ≤ s ≤ r`. -/
theorem ros_rpow_le (x : ℝ) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) :
    |x| ^ s ≤ 1 + x ^ 2 + |x| ^ r := by
  rcases le_total |x| 1 with h | h
  · have := Real.rpow_le_one (abs_nonneg x) h hs
    nlinarith [sq_nonneg x, Real.rpow_nonneg (abs_nonneg x) r]
  · have := Real.rpow_le_rpow_of_exponent_le h hsr
    nlinarith [sq_nonneg x]

omit [Fintype ι] in
/-- Every `|Xᵢ|^s` with `0 ≤ s ≤ r` is integrable when `Xᵢ²` and `|Xᵢ|^r` are. -/
theorem ros_integrable_rpow [IsFiniteMeasure μ] {X : ι → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hX2 : ∀ i, MemLp (X i) 2 μ) {r : ℝ} (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ)
    {s : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (i : ι) : Integrable (fun ω => |X i ω| ^ s) μ := by
  have hsq : Integrable (fun ω => X i ω ^ 2) μ := by
    simpa [sq] using mcs_integrable_mul (hX2 i) (hX2 i)
  refine Integrable.mono' (((integrable_const 1).add hsq).add (hXr i))
    ((continuous_abs.measurable.comp (hXm i)).pow_const s).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact ros_rpow_le _ hs hsr

/-- `μ_s = ∑ E|Xᵢ|^s`. -/
noncomputable def rosMoment (X : ι → Ω → ℝ) (μ : Measure Ω) (s : ℝ) : ℝ :=
  ∑ i, ∫ ω, |X i ω| ^ s ∂μ

/-- `μ₂ = ∑ E Xᵢ²`. -/
theorem ros_moment_two (X : ι → Ω → ℝ) : rosMoment X μ 2 = ∑ i, ∫ ω, X i ω ^ 2 ∂μ := by
  refine sum_congr rfl fun i _ => integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp [sq_abs]

/-- `μ_s ≥ 0`. -/
theorem ros_moment_nonneg (X : ι → Ω → ℝ) (s : ℝ) : 0 ≤ rosMoment X μ s :=
  sum_nonneg fun i _ => integral_nonneg fun ω => by positivity

/-- `E(∑ Xᵢ)² = ∑ E Xᵢ²` for independent, mean-zero, square-integrable `Xᵢ`. -/
theorem ros_sq_sum {X : ι → Ω → ℝ} (hX : iIndepFun X μ) (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX2 : ∀ i, MemLp (X i) 2 μ) : ∫ ω, (∑ i, X i ω) ^ 2 ∂μ = ∑ i, ∫ ω, X i ω ^ 2 ∂μ := by
  have := hX.isProbabilityMeasure
  have hv := IndepFun.variance_sum (μ := μ) (X := X) (s := univ) (fun i _ => hX2 i)
    (fun i _ j _ hij => hX.indepFun hij)
  have hS0 : ∫ ω, (∑ i, X i) ω ∂μ = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hX2 i).integrable one_le_two]
    exact sum_eq_zero fun i _ => hX0 i
  rw [variance_of_integral_eq_zero (memLp_finsetSum' _ fun i _ => hX2 i).aemeasurable hS0] at hv
  simp only [Finset.sum_apply] at hv
  rw [hv]
  refine sum_congr rfl fun i _ => ?_
  rw [variance_of_integral_eq_zero (hX2 i).aemeasurable (hX0 i)]

/-- `T^q = (∑ Xᵢ²)^q` is integrable for `0 ≤ q ≤ r/2`. -/
theorem ros_integrable_T [IsFiniteMeasure μ] {X : ι → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hX2 : ∀ i, MemLp (X i) 2 μ) {r : ℝ} (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ)
    {q : ℝ} (hq : 0 ≤ q) (hqr : 2 * q ≤ r) : Integrable (fun ω => (∑ i, X i ω ^ 2) ^ q) μ := by
  rcases hq.eq_or_lt with h0 | hpos
  · simp [← h0]
  · have := symm_integrable_sumsq_rpow hXm (r := 2 * q) (by positivity)
      (ros_integrable_rpow hXm hX2 hXr (by positivity) hqr)
    simpa [mul_div_cancel_left₀ q two_ne_zero] using this

/-- Hansen, (B.80), p. 997, corrected: for `p > 1` with `2p ≤ r`,
`E T^p ≤ c_{p-1}(μ_{2p} + μ₂ E T^{p-1})` with `c_{p-1} = max(1, 2^{p-2})`. -/
theorem ros_step {X : ι → Ω → ℝ} (hX : iIndepFun X μ)
    (hXm : ∀ i, Measurable (X i)) (hX2 : ∀ i, MemLp (X i) 2 μ) {r : ℝ}
    (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ) {p : ℝ} (hp : 1 < p) (hpr : 2 * p ≤ r) :
    ∫ ω, (∑ i, X i ω ^ 2) ^ p ∂μ ≤ max 1 ((2 : ℝ) ^ (p - 1 - 1)) *
      (rosMoment X μ (2 * p) + rosMoment X μ 2 * ∫ ω, (∑ i, X i ω ^ 2) ^ (p - 1) ∂μ) := by
  classical
  have := hX.isProbabilityMeasure
  set T : Ω → ℝ := fun ω => ∑ i, X i ω ^ 2 with hT
  set c := max 1 ((2 : ℝ) ^ (p - 1 - 1))
  have hc0 : 0 ≤ c := le_trans zero_le_one (le_max_left _ _)
  have hT0 : ∀ ω, 0 ≤ T ω := fun ω => sum_nonneg fun i _ => sq_nonneg _
  set Tm : ι → Ω → ℝ := fun i ω => ∑ j ∈ univ.erase i, X j ω ^ 2
  have hTm0 : ∀ i ω, 0 ≤ Tm i ω := fun i ω => sum_nonneg fun j _ => sq_nonneg _
  have hTsplit : ∀ i ω, T ω = X i ω ^ 2 + Tm i ω := fun i ω => by
    exact (add_sum_erase univ (fun j => X j ω ^ 2) (mem_univ i)).symm
  have hsq : ∀ i, Integrable (fun ω => X i ω ^ 2) μ := fun i => by
    simpa [sq] using mcs_integrable_mul (hX2 i) (hX2 i)
  have hTp : Integrable (fun ω => T ω ^ p) μ :=
    ros_integrable_T hXm hX2 hXr (by linarith) hpr
  have hTp1 : Integrable (fun ω => T ω ^ (p - 1)) μ :=
    ros_integrable_T hXm hX2 hXr (by linarith) (by linarith)
  have h2p : ∀ i, Integrable (fun ω => |X i ω| ^ (2 * p)) μ := fun i =>
    ros_integrable_rpow hXm hX2 hXr (by linarith) hpr i
  -- `T^p = ∑ᵢ Xᵢ² T^{p-1}`
  have hTp_eq : ∀ ω, T ω ^ p = ∑ i, X i ω ^ 2 * T ω ^ (p - 1) := fun ω => by
    rw [← sum_mul]
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add' (hT0 ω) (by linarith), Real.rpow_one]
  -- the pointwise `c_r` bound
  have hpt : ∀ i ω, X i ω ^ 2 * T ω ^ (p - 1) ≤
      c * (|X i ω| ^ (2 * p) + X i ω ^ 2 * Tm i ω ^ (p - 1)) := fun i ω => by
    have h := eq_B_7 (X i ω ^ 2) (Tm i ω) (by linarith : 0 < p - 1)
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (hTm0 i ω), ← hTsplit] at h
    have hx : X i ω ^ 2 * (X i ω ^ 2) ^ (p - 1) = |X i ω| ^ (2 * p) := by
      rw [rad_abs_rpow_eq, mul_div_cancel_left₀ p two_ne_zero]
      conv_rhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add' (sq_nonneg _) (by linarith), Real.rpow_one]
    calc X i ω ^ 2 * T ω ^ (p - 1)
        ≤ X i ω ^ 2 * (c * ((X i ω ^ 2) ^ (p - 1) + Tm i ω ^ (p - 1))) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = c * (|X i ω| ^ (2 * p) + X i ω ^ 2 * Tm i ω ^ (p - 1)) := by rw [← hx]; ring
  -- independence of `Xᵢ²` and `T₋ᵢ^{p-1}`
  have hY : iIndepFun (fun i ω => X i ω ^ 2) μ :=
    hX.comp (fun _ x => x ^ 2) (fun _ => measurable_id.pow_const 2)
  have hind : ∀ i, IndepFun (fun ω => X i ω ^ 2) (fun ω => Tm i ω ^ (p - 1)) μ := fun i => by
    have h := hY.indepFun_finsetSum_of_notMem (fun j => (hXm j).pow_const 2)
      (notMem_erase i univ)
    have h' := h.symm.comp measurable_id (measurable_id.pow_const (p - 1))
    convert h' using 1
    · rfl
    · funext ω; simp [Tm, Finset.sum_apply]
  have hTm : ∀ i, Integrable (fun ω => Tm i ω ^ (p - 1)) μ := fun i => by
    refine Integrable.mono' hTp1 ((Finset.measurable_sum _ fun j _ =>
      (hXm j).pow_const 2).pow_const _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hTm0 i ω])]
    refine Real.rpow_le_rpow (hTm0 i ω) ?_ (by linarith)
    rw [hTsplit i ω]; linarith [sq_nonneg (X i ω)]
  have hcross : ∀ i, ∫ ω, X i ω ^ 2 * Tm i ω ^ (p - 1) ∂μ ≤
      (∫ ω, X i ω ^ 2 ∂μ) * ∫ ω, T ω ^ (p - 1) ∂μ := fun i => by
    have := (hind i).integral_mul_eq_mul_integral (hsq i).aestronglyMeasurable
      (hTm i).aestronglyMeasurable
    simp only [Pi.mul_apply] at this
    rw [this]
    refine mul_le_mul_of_nonneg_left (integral_mono (hTm i) hTp1 fun ω => ?_)
      (integral_nonneg fun ω => sq_nonneg _)
    refine Real.rpow_le_rpow (hTm0 i ω) ?_ (by linarith)
    rw [hTsplit i ω]; linarith [sq_nonneg (X i ω)]
  have hprod : ∀ i, Integrable (fun ω => X i ω ^ 2 * Tm i ω ^ (p - 1)) μ := fun i =>
    (hind i).integrable_mul (hsq i) (hTm i)
  have hterm : ∀ i, Integrable (fun ω => X i ω ^ 2 * T ω ^ (p - 1)) μ := fun i => by
    refine Integrable.mono' hTp (((hXm i).pow_const 2).mul ((Finset.measurable_sum _
      fun j _ => (hXm j).pow_const 2).pow_const _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hT0 ω]), hTp_eq ω]
    exact single_le_sum (f := fun i => X i ω ^ 2 * T ω ^ (p - 1))
      (fun j _ => by positivity [hT0 ω]) (mem_univ i)
  calc ∫ ω, T ω ^ p ∂μ = ∑ i, ∫ ω, X i ω ^ 2 * T ω ^ (p - 1) ∂μ := by
        simp_rw [hTp_eq]; rw [integral_finsetSum _ fun i _ => hterm i]
    _ ≤ ∑ i, c * (∫ ω, |X i ω| ^ (2 * p) ∂μ + ∫ ω, X i ω ^ 2 * Tm i ω ^ (p - 1) ∂μ) := by
        refine sum_le_sum fun i _ => ?_
        rw [← integral_add (h2p i) (hprod i), ← integral_const_mul]
        exact integral_mono (hterm i) (((h2p i).add (hprod i)).const_mul _) (hpt i)
    _ ≤ ∑ i, c * (∫ ω, |X i ω| ^ (2 * p) ∂μ +
          (∫ ω, X i ω ^ 2 ∂μ) * ∫ ω, T ω ^ (p - 1) ∂μ) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (add_le_add le_rfl (hcross i)) hc0
    _ = c * (rosMoment X μ (2 * p) + rosMoment X μ 2 * ∫ ω, T ω ^ (p - 1) ∂μ) := by
        rw [← mul_sum, sum_add_distrib, ← sum_mul, ros_moment_two, rosMoment]

/-- `E T = μ₂`. -/
theorem ros_integral_T [IsFiniteMeasure μ] {X : ι → Ω → ℝ} (hX2 : ∀ i, MemLp (X i) 2 μ) :
    ∫ ω, ∑ i, X i ω ^ 2 ∂μ = rosMoment X μ 2 := by
  rw [integral_finsetSum _ fun i _ => by simpa [sq] using mcs_integrable_mul (hX2 i) (hX2 i),
    ros_moment_two]

/-- Hansen, (B.81), p. 997: for `1 ≤ p ≤ 2` with `2p ≤ r`, `E T^p ≤ μ_{2p} + μ₂^p`
(`c_{p-1} = 1` and Jensen `E T^{p-1} ≤ (E T)^{p-1}`). -/
theorem ros_base {X : ι → Ω → ℝ} (hX : iIndepFun X μ)
    (hXm : ∀ i, Measurable (X i)) (hX2 : ∀ i, MemLp (X i) 2 μ) {r : ℝ}
    (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hpr : 2 * p ≤ r) :
    ∫ ω, (∑ i, X i ω ^ 2) ^ p ∂μ ≤ rosMoment X μ (2 * p) + rosMoment X μ 2 ^ p := by
  classical
  have := hX.isProbabilityMeasure
  have hμ2 := ros_moment_nonneg (μ := μ) X 2
  rcases hp1.eq_or_lt with h1 | h1
  · subst h1
    simp only [Real.rpow_one, mul_one]
    rw [ros_integral_T hX2]
    linarith [ros_moment_nonneg (μ := μ) X 2]
  · have hstep := ros_step hX hXm hX2 hXr h1 hpr
    have hc : max 1 ((2 : ℝ) ^ (p - 1 - 1)) = 1 :=
      max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
    rw [hc, one_mul] at hstep
    have hT0 : ∀ ω, 0 ≤ ∑ i, X i ω ^ 2 := fun ω => sum_nonneg fun i _ => sq_nonneg _
    have hTi : Integrable (fun ω => ∑ i, X i ω ^ 2) μ :=
      integrable_finsetSum univ fun i _ => by simpa [sq] using mcs_integrable_mul (hX2 i) (hX2 i)
    have hJ : ∫ ω, (∑ i, X i ω ^ 2) ^ (p - 1) ∂μ ≤ rosMoment X μ 2 ^ (p - 1) := by
      have hconc := Real.concaveOn_rpow (p := p - 1) (by linarith) (by linarith)
      have := ConcaveOn.le_map_integral hconc
        (Real.continuous_rpow_const (by linarith : 0 ≤ p - 1)).continuousOn isClosed_Ici
        (Filter.Eventually.of_forall fun ω => Set.mem_Ici.mpr (hT0 ω)) hTi
        (ros_integrable_T hXm hX2 hXr (by linarith) (by linarith))
      rwa [ros_integral_T hX2] at this
    calc ∫ ω, (∑ i, X i ω ^ 2) ^ p ∂μ
        ≤ rosMoment X μ (2 * p) + rosMoment X μ 2 * ∫ ω, (∑ i, X i ω ^ 2) ^ (p - 1) ∂μ := hstep
      _ ≤ rosMoment X μ (2 * p) + rosMoment X μ 2 * rosMoment X μ 2 ^ (p - 1) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hJ hμ2)
      _ = rosMoment X μ (2 * p) + rosMoment X μ 2 ^ p := by
          congr 1
          conv_rhs => rw [show p = 1 + (p - 1) by ring]
          rw [Real.rpow_add' hμ2 (by linarith), Real.rpow_one]

/-- Hansen, p. 997, the interpolation step: for `4 < s ≤ r`, `μ₂ μ_{s-2} ≤ μ₂^{s/2} + μ_s`, by
Hölder's inequality (B.31) for each `i`, Hölder's inequality (B.11) over `i`, and the geometric
mean inequality (B.4). -/
theorem ros_interp [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hX2 : ∀ i, MemLp (X i) 2 μ) {r : ℝ} (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ)
    {s : ℝ} (hs : 4 < s) (hsr : s ≤ r) :
    rosMoment X μ 2 * rosMoment X μ (s - 2) ≤ rosMoment X μ 2 ^ (s / 2) + rosMoment X μ s := by
  set θ := 2 / (s - 2) with hθ
  have hs2 : 0 < s - 2 := by linarith
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one hs2]; linarith
  set a : ι → ℝ := fun i => ∫ ω, |X i ω| ^ (2 : ℝ) ∂μ
  set b : ι → ℝ := fun i => ∫ ω, |X i ω| ^ s ∂μ
  have ha0 : ∀ i, 0 ≤ a i := fun i => integral_nonneg fun ω => by positivity
  have hb0 : ∀ i, 0 ≤ b i := fun i => integral_nonneg fun ω => by positivity
  -- Hölder for each `i`: `E|Xᵢ|^{s-2} ≤ aᵢ^θ bᵢ^{1-θ}`
  have hpq : (1 / θ).HolderConjugate (1 / (1 - θ)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [one_div]; exact (one_lt_inv₀ hθ0).mpr hθ1, ?_⟩
    field_simp; ring
  have hmem : ∀ i (u e : ℝ), 0 < e → 0 ≤ u * e → u * e ≤ r →
      MemLp (fun ω => |X i ω| ^ u) (ENNReal.ofReal e) μ := by
    intro i u e he ht htr
    have hm : AEStronglyMeasurable (fun ω => |X i ω| ^ u) μ :=
      ((continuous_abs.measurable.comp (hXm i)).pow_const _).aestronglyMeasurable
    refine (integrable_norm_rpow_iff hm (by simpa using he) ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal he.le]
    refine (ros_integrable_rpow hXm hX2 hXr ht htr i).congr
      (Filter.Eventually.of_forall fun ω => ?_)
    beta_reduce
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _)]
  have h1θ : 1 - θ ≠ 0 := by linarith
  have hθe : 2 * θ + s * (1 - θ) = s - 2 := by rw [hθ]; field_simp; ring
  have hi : ∀ i, ∫ ω, |X i ω| ^ (s - 2) ∂μ ≤ a i ^ θ * b i ^ (1 - θ) := by
    intro i
    have h := probability_holder (μ := μ) hpq
      (f := fun ω => |X i ω| ^ (2 * θ)) (g := fun ω => |X i ω| ^ (s * (1 - θ)))
      (h := fun ω => |X i ω| ^ (s - 2))
      (Filter.Eventually.of_forall fun ω => by positivity)
      (Filter.Eventually.of_forall fun ω => by positivity)
      (hmem i (2 * θ) (1 / θ) (by positivity)
        (by rw [mul_assoc, mul_one_div_cancel hθ0.ne', mul_one]; norm_num)
        (by rw [mul_assoc, mul_one_div_cancel hθ0.ne', mul_one]; linarith))
      (hmem i (s * (1 - θ)) (1 / (1 - θ)) (by rw [one_div_pos]; linarith)
        (by rw [mul_assoc, mul_one_div_cancel h1θ, mul_one]; linarith)
        (by rw [mul_assoc, mul_one_div_cancel h1θ, mul_one]; linarith))
      (Filter.Eventually.of_forall fun ω => by positivity)
      (Filter.Eventually.of_forall fun ω => by
        rw [← Real.rpow_add' (abs_nonneg _) (by rw [hθe]; linarith), hθe])
    refine h.trans (le_of_eq ?_)
    have e1 : ∀ ω, (|X i ω| ^ (2 * θ)) ^ (1 / θ) = |X i ω| ^ (2 : ℝ) := fun ω => by
      rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; field_simp
    have e2 : ∀ ω, (|X i ω| ^ (s * (1 - θ))) ^ (1 / (1 - θ)) = |X i ω| ^ s := fun ω => by
      rw [← Real.rpow_mul (abs_nonneg _)]; congr 1
      have : (1 - θ) ≠ 0 := by linarith
      field_simp
    simp_rw [e1, e2]
    simp only [one_div_one_div]
    rfl
  -- Hölder over `i`
  have hsum : rosMoment X μ (s - 2) ≤ rosMoment X μ 2 ^ θ * rosMoment X μ s ^ (1 - θ) := by
    have h := Real.inner_le_Lp_mul_Lq_of_nonneg univ hpq (f := fun i => a i ^ θ)
      (g := fun i => b i ^ (1 - θ)) (fun i _ => by positivity [ha0 i])
      (fun i _ => by positivity [hb0 i])
    simp only [← Real.rpow_mul (ha0 _), ← Real.rpow_mul (hb0 _),
      mul_one_div_cancel hθ0.ne', mul_one_div_cancel (by linarith : (1 - θ) ≠ 0),
      Real.rpow_one, one_div_one_div] at h
    exact (sum_le_sum fun i _ => hi i).trans h
  have hμ2 := ros_moment_nonneg (μ := μ) X 2
  have hμs := ros_moment_nonneg (μ := μ) X s
  -- the geometric mean inequality
  have hgm := Real.geom_mean_le_arith_mean2_weighted hθ0.le (by linarith : 0 ≤ 1 - θ)
    (Real.rpow_nonneg hμ2 (s / 2)) hμs (by ring)
  have hpow : rosMoment X μ 2 * rosMoment X μ 2 ^ θ = (rosMoment X μ 2 ^ (s / 2)) ^ θ := by
    have hexp : s / 2 * θ = 1 + θ := by rw [hθ]; field_simp; ring
    rw [← Real.rpow_mul hμ2, hexp, Real.rpow_one_add' hμ2 (by linarith)]
  calc rosMoment X μ 2 * rosMoment X μ (s - 2)
      ≤ rosMoment X μ 2 * (rosMoment X μ 2 ^ θ * rosMoment X μ s ^ (1 - θ)) :=
        mul_le_mul_of_nonneg_left hsum hμ2
    _ = (rosMoment X μ 2 ^ (s / 2)) ^ θ * rosMoment X μ s ^ (1 - θ) := by rw [← hpow]; ring
    _ ≤ θ * rosMoment X μ 2 ^ (s / 2) + (1 - θ) * rosMoment X μ s := hgm
    _ ≤ rosMoment X μ 2 ^ (s / 2) + rosMoment X μ s := by
        nlinarith [Real.rpow_nonneg hμ2 (s / 2)]

/-- Hansen, (B.82), p. 997: for `2 ≤ s ≤ r`, `E T^{s/2} ≤ 2^{s(s-2)/8}(μ_s + μ₂^{s/2})`, by
induction in steps of `2` from the base case `2 ≤ s ≤ 4`. -/
theorem ros_recursion {X : ι → Ω → ℝ} (hX : iIndepFun X μ)
    (hXm : ∀ i, Measurable (X i)) (hX2 : ∀ i, MemLp (X i) 2 μ) {r : ℝ}
    (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ) (k : ℕ) :
    ∀ s : ℝ, 2 ≤ s → s ≤ 4 + 2 * k → s ≤ r →
      ∫ ω, (∑ i, X i ω ^ 2) ^ (s / 2) ∂μ ≤
        2 ^ (s * (s - 2) / 8) * (rosMoment X μ s + rosMoment X μ 2 ^ (s / 2)) := by
  classical
  have := hX.isProbabilityMeasure
  have hμ2 := ros_moment_nonneg (μ := μ) X 2
  induction k with
  | zero =>
    intro s hs2 hs4 hsr
    have h := ros_base hX hXm hX2 hXr (p := s / 2) (by linarith) (by push_cast at hs4; linarith)
      (by linarith)
    rw [mul_div_cancel₀ s two_ne_zero] at h
    refine h.trans (le_mul_of_one_le_left (add_nonneg (ros_moment_nonneg X s)
      (Real.rpow_nonneg hμ2 _)) (Real.one_le_rpow (by norm_num) (by nlinarith)))
  | succ k ih =>
    intro s hs2 hs4 hsr
    by_cases hsk : s ≤ 4 + 2 * k
    · exact ih s hs2 hsk hsr
    push Not at hsk
    have hs4' : 4 < s := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    have hIH := ih (s - 2) (by linarith) (by push_cast at hs4; linarith) (by linarith)
    have hstep := ros_step hX hXm hX2 hXr (p := s / 2) (by linarith) (by linarith)
    have hc : max 1 ((2 : ℝ) ^ (s / 2 - 1 - 1)) = 2 ^ (s / 2 - 2) := by
      rw [max_eq_right (Real.one_le_rpow (by norm_num) (by linarith))]; ring_nf
    rw [hc, mul_div_cancel₀ s two_ne_zero,
      show s / 2 - 1 = (s - 2) / 2 by ring] at hstep
    have hint := ros_interp hXm hX2 hXr hs4' hsr
    set A := (2 : ℝ) ^ (s / 2 - 2) with hA
    set B := (2 : ℝ) ^ ((s - 2) * (s - 2 - 2) / 8) with hB
    have hA0 : 0 < A := by positivity
    have hB1 : 1 ≤ B := Real.one_le_rpow (by norm_num) (by nlinarith)
    have hμs := ros_moment_nonneg (μ := μ) X s
    have hμs2 := ros_moment_nonneg (μ := μ) X (s - 2)
    have hpow : rosMoment X μ 2 * rosMoment X μ 2 ^ ((s - 2) / 2) = rosMoment X μ 2 ^ (s / 2) := by
      rw [← Real.rpow_one_add' hμ2 (by linarith)]; congr 1; ring
    have hexp : (2 : ℝ) ^ (s * (s - 2) / 8) = A * B * 2 := by
      rw [hA, hB, ← Real.rpow_add (by norm_num), ← Real.rpow_add_one (by norm_num)]
      congr 1; ring
    calc ∫ ω, (∑ i, X i ω ^ 2) ^ (s / 2) ∂μ
        ≤ A * (rosMoment X μ s + rosMoment X μ 2 * ∫ ω, (∑ i, X i ω ^ 2) ^ ((s - 2) / 2) ∂μ) :=
          hstep
      _ ≤ A * (rosMoment X μ s + rosMoment X μ 2 *
            (B * (rosMoment X μ (s - 2) + rosMoment X μ 2 ^ ((s - 2) / 2)))) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hIH hμ2))
            hA0.le
      _ ≤ A * (B * (rosMoment X μ s + rosMoment X μ 2 * rosMoment X μ (s - 2) +
            rosMoment X μ 2 ^ (s / 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ hA0.le
          rw [← hpow]
          nlinarith [mul_nonneg hμ2 hμs2, Real.rpow_nonneg hμ2 ((s - 2) / 2)]
      _ ≤ A * (B * (2 * (rosMoment X μ s + rosMoment X μ 2 ^ (s / 2)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by linarith)) hA0.le
          linarith
      _ = 2 ^ (s * (s - 2) / 8) * (rosMoment X μ s + rosMoment X μ 2 ^ (s / 2)) := by
          rw [hexp]; ring

/-- Hansen, (B.50), p. 984: the Rosenthal constant `R_r = 2^{r(r-2)/8} M_r` that the book's
proof establishes. -/
noncomputable def rosConst (r : ℝ) : ℝ := 2 ^ (r * (r - 2) / 8) * mzConst r

/-- `R_r ≥ 1` for `0 < r ≤ 2`. -/
theorem rosConst_ge_one {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) : 1 ≤ rosConst r := by
  simp only [rosConst, mzConst, khintchineConst, hr2, ite_true, mul_one]
  rw [← Real.rpow_add (by norm_num)]
  exact Real.one_le_rpow (by norm_num) (by nlinarith)

/-- Hansen, (B.50), p. 984, **Rosenthal's inequality**: for `r > 0` and independent `Xᵢ` with
`E Xᵢ = 0`, `E Xᵢ² < ∞` and `E|Xᵢ|^r < ∞`,
`E|∑ Xᵢ|^r ≤ R_r {(∑ E Xᵢ²)^{r/2} + ∑ E|Xᵢ|^r}` with `R_r = 2^{r(r-2)/8} M_r`. -/
theorem eq_B_50 {X : ι → Ω → ℝ} (hX : iIndepFun X μ)
    (hXm : ∀ i, Measurable (X i)) (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0) (hX2 : ∀ i, MemLp (X i) 2 μ)
    {r : ℝ} (hr : 0 < r) (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ) :
    ∫ ω, |∑ i, X i ω| ^ r ∂μ ≤
      rosConst r * ((∑ i, ∫ ω, X i ω ^ 2 ∂μ) ^ (r / 2) + ∑ i, ∫ ω, |X i ω| ^ r ∂μ) := by
  classical
  have := hX.isProbabilityMeasure
  have hμ2 := ros_moment_nonneg (μ := μ) X 2
  have hμr := ros_moment_nonneg (μ := μ) X r
  rw [← ros_moment_two]
  change _ ≤ rosConst r * (rosMoment X μ 2 ^ (r / 2) + rosMoment X μ r)
  have hS2 : MemLp (fun ω => ∑ i, X i ω) 2 μ := memLp_finsetSum _ fun i _ => hX2 i
  by_cases hr2 : r ≤ 2
  · -- Lyapunov
    have hsq : Integrable (fun ω => |∑ i, X i ω| ^ (2 : ℝ)) μ := by
      refine (mcs_integrable_mul hS2 hS2).congr (Filter.Eventually.of_forall fun ω => ?_)
      simp [sq]
    have hL := probability_lyapunov hr hr2 (fun ω => abs_nonneg (∑ i, X i ω))
      (continuous_abs.comp_aestronglyMeasurable hS2.aestronglyMeasurable) hsq
    have hE2 : ∫ ω, |∑ i, X i ω| ^ (2 : ℝ) ∂μ = rosMoment X μ 2 := by
      rw [ros_moment_two, ← ros_sq_sum hX hX0 hX2]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp [sq_abs])
    rw [hE2] at hL
    have hI0 : 0 ≤ ∫ ω, |∑ i, X i ω| ^ r ∂μ := integral_nonneg fun ω => by positivity
    have h1 : ∫ ω, |∑ i, X i ω| ^ r ∂μ ≤ rosMoment X μ 2 ^ (r / 2) := by
      have := Real.rpow_le_rpow (by positivity) hL hr.le
      rwa [← Real.rpow_mul hI0, one_div_mul_cancel hr.ne', Real.rpow_one,
        ← Real.rpow_mul hμ2, one_div_mul_eq_div] at this
    calc ∫ ω, |∑ i, X i ω| ^ r ∂μ ≤ rosMoment X μ 2 ^ (r / 2) := h1
      _ ≤ 1 * (rosMoment X μ 2 ^ (r / 2) + rosMoment X μ r) := by
          rw [one_mul]; linarith
      _ ≤ rosConst r * (rosMoment X μ 2 ^ (r / 2) + rosMoment X μ r) :=
          mul_le_mul_of_nonneg_right (rosConst_ge_one hr hr2) (by positivity)
  · push Not at hr2
    have hMZ := eq_B_47 hX hXm (fun i => (hX2 i).integrable one_le_two) hX0 (by linarith) hXr
    have hrec := ros_recursion hX hXm hX2 hXr (⌈r⌉₊) r (by linarith)
      (by have := Nat.le_ceil r; linarith) le_rfl
    calc ∫ ω, |∑ i, X i ω| ^ r ∂μ ≤ mzConst r * ∫ ω, (∑ i, X i ω ^ 2) ^ (r / 2) ∂μ := hMZ
      _ ≤ mzConst r * (2 ^ (r * (r - 2) / 8) * (rosMoment X μ r + rosMoment X μ 2 ^ (r / 2))) :=
          mul_le_mul_of_nonneg_left hrec (mzConst_pos r).le
      _ = rosConst r * (rosMoment X μ 2 ^ (r / 2) + rosMoment X μ r) := by
          rw [rosConst]; ring

/-- Hansen, proof of (B.50), pp. 996–997, as printed: with `Sₙ = ∑ Xᵢ²` the `c_r` step writes
`|Sₙ|^{r/2-1} = |Xᵢ + ∑_{j≠i} Xⱼ|^{r/2-1}` and the expansion writes
`E[Sₙ|Sₙ|^{r/2-1}] = ∑ E[Xᵢ²|Sₙ|^{r-2}]`. Both are false: with one summand `X₁ = 2` and `r = 6`,
`|4|² = 16 ≠ |2|² = 4` and `4 · |4|² = 64 ≠ 4 · |4|⁴ = 1024`. -/
theorem ros_printed_false :
    ¬ (∀ (x r : ℝ), 2 < r → |x ^ 2| ^ (r / 2 - 1) = |x| ^ (r / 2 - 1)) ∧
      ¬ (∀ (x r : ℝ), 2 < r → x ^ 2 * |x ^ 2| ^ (r / 2 - 1) = x ^ 2 * |x ^ 2| ^ (r - 2)) := by
  have e2 : (6 : ℝ) / 2 - 1 = ((2 : ℕ) : ℝ) := by norm_num
  have e4 : (6 : ℝ) - 2 = ((4 : ℕ) : ℝ) := by norm_num
  constructor
  · intro h
    have := h 2 6 (by norm_num)
    rw [e2, Real.rpow_natCast, Real.rpow_natCast] at this
    norm_num at this
  · intro h
    have := h 2 6 (by norm_num)
    rw [e2, e4, Real.rpow_natCast, Real.rpow_natCast] at this
    norm_num at this

end Econometrics.Inequalities

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The von Bahr–Esseen inequality

Hansen (2022), (B.42), p. 983, with the proof of §B.5, pp. 990–991.

For independent, mean-zero `Xᵢ` and `0 < r ≤ 2`, `E|∑ Xᵢ|^r ≤ 2 ∑ E|Xᵢ|^r` (`eq_B_42`).

* `0 < r ≤ 1`: the `c_r` inequality (B.5), as in the book.
* `1 ≤ r ≤ 2` (the book's case `1 < r < 2` and the case `r = 2`): the book follows von Bahr and
  Esseen (1965) through the characteristic-function representation (B.59)–(B.60) of `E|X|^r`.
  Here a direct argument is used instead: the elementary inequality
  `|a + b|^r ≤ |a|^r + r ψ(a) b + 2|b|^r` with `ψ(a) = sign(a)|a|^{r-1}` (`vbe_pointwise`,
  reduced by homogeneity to `|1 + β|^r ≤ 1 + rβ + 2|β|^r`, `vbe_core`) gives
  `E|U + Y|^r ≤ E|U|^r + 2E|Y|^r` for `Y` independent of `U` with `E Y = 0` (`vbe_step`), and
  induction on the number of summands gives (B.42) (`vbe_sum`).
* The book's elementary steps (B.61) `1 - R² ≤ 2(1 - R)` for `|R| ≤ 1` and (B.64)
  `1 - ∏ aᵢ ≤ ∑ (1 - aᵢ)` for `|aᵢ| ≤ 1` are proved (`eq_B_61`, `eq_B_64`); the Fourier
  representation (B.59)–(B.60), (B.62)–(B.63) and (B.65) are not needed (docs/source-map.md).
-/

namespace Econometrics.Inequalities

open MeasureTheory ProbabilityTheory Real Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Hansen, (B.61), p. 990, the real-variable step: if `R² ≤ |C|²` then
`1 - |C|² ≤ 1 - R² = (1 - R)(1 + R) ≤ 2(1 - R)` (the last step holds for every real `R`). -/
theorem eq_B_61 {R C2 : ℝ} (hC : R ^ 2 ≤ C2) :
    1 - C2 ≤ 1 - R ^ 2 ∧ 1 - R ^ 2 = (1 - R) * (1 + R) ∧ (1 - R) * (1 + R) ≤ 2 * (1 - R) :=
  ⟨by linarith, by ring, by nlinarith [sq_nonneg (1 - R)]⟩

/-- Hansen, (B.64), p. 991: if `|aᵢ| ≤ 1` then `1 - ∏ aᵢ ≤ ∑ (1 - aᵢ)` (the book's two-term case
and induction). -/
theorem eq_B_64 {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, |a i| ≤ 1) :
    1 - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (1 - a i) ∧ |∏ i ∈ s, a i| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => ha i (mem_insert_of_mem hi)
    have hj1 := ha j (mem_insert_self j s)
    rw [prod_insert hj, sum_insert hj, abs_mul]
    refine ⟨?_, (mul_le_mul hj1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)⟩
    have hP := (abs_le.mp h2).2
    have hA := (abs_le.mp hj1).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hP)]

/-- `ψ(a) = sign(a)|a|^{r-1}` (with `ψ(0) = |0|^{r-1}`). -/
noncomputable def vbePsi (r a : ℝ) : ℝ := if 0 ≤ a then |a| ^ (r - 1) else -|a| ^ (r - 1)

/-- The core inequality: for `1 ≤ r ≤ 2` and real `β`, `|1 + β|^r ≤ 1 + rβ + 2|β|^r`. -/
theorem vbe_core {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (β : ℝ) :
    |1 + β| ^ r ≤ 1 + r * β + 2 * |β| ^ r := by
  -- the case `|β| ≤ 1`, with constant `1`
  have hsmall : ∀ γ : ℝ, |γ| ≤ 1 → |1 + γ| ^ r ≤ 1 + r * γ + |γ| ^ r := by
    intro γ hγ
    have hs : -1 ≤ 2 * γ + γ ^ 2 := by nlinarith [sq_nonneg (1 + γ)]
    have hB := rpow_one_add_le_one_add_mul_self hs (p := r / 2) (by linarith) (by linarith)
    rw [rad_abs_rpow_eq, show (1 + γ) ^ 2 = 1 + (2 * γ + γ ^ 2) by ring]
    refine hB.trans ?_
    have h2 : γ ^ 2 ≤ |γ| ^ r := by
      rw [← sq_abs, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hγ (by linarith)
        (by norm_num; linarith)
    nlinarith [sq_nonneg γ]
  rcases le_or_gt |β| 1 with hβ | hβ
  · have := hsmall β hβ
    linarith [Real.rpow_nonneg (abs_nonneg β) r]
  rcases lt_or_gt_of_ne (show β ≠ 0 by intro h; rw [h, abs_zero] at hβ; linarith) with hneg | hpos
  · -- `β < -1`
    have hb : β < -1 := by
      rw [abs_of_neg hneg] at hβ; linarith
    have habs : |1 + β| ≤ |β| := by
      rw [abs_of_neg (by linarith : 1 + β < 0), abs_of_neg hneg]; linarith
    have h1 : |1 + β| ^ r ≤ |β| ^ r := Real.rpow_le_rpow (abs_nonneg _) habs (by linarith)
    have hBern := one_add_mul_self_le_rpow_one_add (s := |β| - 1) (by linarith [abs_nonneg β]) hr1
    rw [show 1 + (|β| - 1) = |β| by ring] at hBern
    rw [abs_of_neg hneg] at hBern h1 ⊢
    nlinarith
  · -- `β > 1`: apply the small case to `1/β`
    have hb1 : 1 < β := by rw [abs_of_pos hpos] at hβ; exact hβ
    set γ := 1 / β
    have hγ0 : 0 < γ := by positivity
    have hγ1 : |γ| ≤ 1 := by
      rw [abs_of_pos hγ0, div_le_one hpos]; linarith
    have hs := hsmall γ hγ1
    have hβr : 0 < β ^ r := by positivity
    have e1 : |1 + β| ^ r = β ^ r * |1 + γ| ^ r := by
      rw [abs_of_pos (by linarith), abs_of_pos (by positivity), ← Real.mul_rpow hpos.le
        (by positivity)]
      congr 1; simp only [γ]; field_simp; ring
    have e2 : β ^ r * (1 + r * γ + |γ| ^ r) = β ^ r + r * β ^ (r - 1) + 1 := by
      rw [abs_of_pos hγ0]
      simp only [γ]
      rw [Real.div_rpow zero_le_one hpos.le, Real.one_rpow, Real.rpow_sub_one hpos.ne']
      field_simp
    have h3 : β ^ (r - 1) ≤ β := by
      conv_rhs => rw [← Real.rpow_one β]
      exact Real.rpow_le_rpow_of_exponent_le hb1.le (by linarith)
    rw [e1, abs_of_pos hpos]
    calc β ^ r * |1 + γ| ^ r ≤ β ^ r * (1 + r * γ + |γ| ^ r) :=
          mul_le_mul_of_nonneg_left hs hβr.le
      _ = β ^ r + r * β ^ (r - 1) + 1 := e2
      _ ≤ 1 + r * β + 2 * β ^ r := by nlinarith

/-- The pointwise inequality `|a + b|^r ≤ |a|^r + r ψ(a) b + 2|b|^r` for `1 ≤ r ≤ 2`. -/
theorem vbe_pointwise {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (a b : ℝ) :
    |a + b| ^ r ≤ |a| ^ r + r * vbePsi r a * b + 2 * |b| ^ r := by
  rcases eq_or_ne a 0 with ha | ha
  · subst ha
    simp only [zero_add, abs_zero, Real.zero_rpow (by linarith : r ≠ 0), vbePsi, le_refl,
      ite_true]
    rcases eq_or_lt_of_le hr1 with h | h
    · subst h
      simp only [sub_self, Real.rpow_zero, Real.rpow_one, one_mul, mul_one]
      linarith [neg_abs_le b]
    · rw [Real.zero_rpow (by linarith)]
      nlinarith [Real.rpow_nonneg (abs_nonneg b) r]
  · have hpos : 0 < |a| := abs_pos.mpr ha
    have hcore := vbe_core hr1 hr2 (b / a)
    have har : 0 < |a| ^ r := by positivity
    have e1 : |a + b| ^ r = |a| ^ r * |1 + b / a| ^ r := by
      rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul]
      congr 2; field_simp
    have e2 : |b| ^ r = |a| ^ r * |b / a| ^ r := by
      rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul]
      congr 2; field_simp
    have e3 : r * vbePsi r a * b = |a| ^ r * (r * (b / a)) := by
      have hpsi : vbePsi r a = |a| ^ r / a := by
        unfold vbePsi
        rw [Real.rpow_sub_one hpos.ne']
        split_ifs with h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_neg (not_le.mp h0)]; field_simp
      rw [hpsi]; field_simp
    rw [e1, e2, e3]
    nlinarith

/-- Hansen, the induction step behind (B.42): for `1 ≤ r ≤ 2`, `Y` independent of `U` with
`E Y = 0`, `E|U + Y|^r ≤ E|U|^r + 2E|Y|^r`. -/
theorem vbe_step [IsProbabilityMeasure μ] {U Y : Ω → ℝ} (hUm : Measurable U) (hYm : Measurable Y)
    (hUY : IndepFun U Y μ) (hY0 : ∫ ω, Y ω ∂μ = 0) {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (hUr : Integrable (fun ω => |U ω| ^ r) μ) (hYr : Integrable (fun ω => |Y ω| ^ r) μ) :
    ∫ ω, |U ω + Y ω| ^ r ∂μ ≤ ∫ ω, |U ω| ^ r ∂μ + 2 * ∫ ω, |Y ω| ^ r ∂μ := by
  have hψm : Measurable (vbePsi r) := by
    unfold vbePsi
    exact Measurable.ite measurableSet_Ici ((continuous_abs.measurable).pow_const _)
      ((continuous_abs.measurable).pow_const _).neg
  have hle : ∀ x : ℝ, |vbePsi r x| ≤ 1 + |x| ^ r := fun x => by
    have hr0 : 0 ≤ r - 1 := by linarith
    have hrr : r - 1 ≤ r := by linarith
    have hn := Real.rpow_nonneg (abs_nonneg x) r
    have h' : |x| ^ (r - 1) ≤ 1 + |x| ^ r := by
      rcases le_total |x| 1 with hx | hx
      · have := Real.rpow_le_one (abs_nonneg x) hx hr0
        linarith
      · have := Real.rpow_le_rpow_of_exponent_le hx hrr
        linarith
    unfold vbePsi
    split_ifs <;> simp [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), h']
  have hψU : Integrable (fun ω => vbePsi r (U ω)) μ :=
    Integrable.mono' ((integrable_const 1).add hUr) (hψm.comp hUm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hle _)
  have hYi : Integrable Y μ :=
    Integrable.mono' ((integrable_const 1).add hYr) hYm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        simp only [Pi.add_apply]
        rcases le_total |Y ω| 1 with h | h
        · linarith [Real.rpow_nonneg (abs_nonneg (Y ω)) r]
        · linarith [Real.self_le_rpow_of_one_le h hr1])
  have hind : IndepFun (fun ω => vbePsi r (U ω)) Y μ := hUY.comp hψm measurable_id
  have hprod : Integrable (fun ω => vbePsi r (U ω) * Y ω) μ := hind.integrable_mul hψU hYi
  have hcross : ∫ ω, vbePsi r (U ω) * Y ω ∂μ = 0 := by
    have := hind.integral_mul_eq_mul_integral (hψm.comp hUm).aestronglyMeasurable
      hYm.aestronglyMeasurable
    simp only [Pi.mul_apply] at this
    rw [this, hY0, mul_zero]
  have hrhs : Integrable (fun ω => |U ω| ^ r + r * vbePsi r (U ω) * Y ω + 2 * |Y ω| ^ r) μ :=
    (hUr.add (by simpa [mul_assoc] using hprod.const_mul r)).add (hYr.const_mul 2)
  have hlhs : Integrable (fun ω => |U ω + Y ω| ^ r) μ := by
    refine Integrable.mono' ((hUr.add hYr).const_mul (2 ^ (r - 1)))
      ((continuous_abs.measurable.comp (hUm.add hYm)).pow_const r).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h := eq_B_7 (U ω) (Y ω) (by linarith : 0 < r)
    rwa [max_eq_right (Real.one_le_rpow (by norm_num) (by linarith))] at h
  calc ∫ ω, |U ω + Y ω| ^ r ∂μ
      ≤ ∫ ω, (|U ω| ^ r + r * vbePsi r (U ω) * Y ω + 2 * |Y ω| ^ r) ∂μ :=
        integral_mono hlhs hrhs fun ω => vbe_pointwise hr1 hr2 _ _
    _ = ∫ ω, |U ω| ^ r ∂μ + r * ∫ ω, vbePsi r (U ω) * Y ω ∂μ + 2 * ∫ ω, |Y ω| ^ r ∂μ := by
        have hm : Integrable (fun ω => r * vbePsi r (U ω) * Y ω) μ := by
          simpa [mul_assoc] using hprod.const_mul r
        have e : ∫ ω, r * vbePsi r (U ω) * Y ω ∂μ = r * ∫ ω, vbePsi r (U ω) * Y ω ∂μ := by
          rw [← integral_const_mul]; simp only [mul_assoc]
        rw [integral_add (f := fun ω => |U ω| ^ r + r * vbePsi r (U ω) * Y ω)
          (g := fun ω => 2 * |Y ω| ^ r) (hUr.add hm) (hYr.const_mul 2),
          integral_add (f := fun ω => |U ω| ^ r) (g := fun ω => r * vbePsi r (U ω) * Y ω)
            hUr hm, e, integral_const_mul]
    _ = ∫ ω, |U ω| ^ r ∂μ + 2 * ∫ ω, |Y ω| ^ r ∂μ := by rw [hcross]; ring

variable {ι : Type*}

/-- (B.42) for `1 ≤ r ≤ 2` over any finite set of indices, by induction with `vbe_step`. -/
theorem vbe_sum [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} (hX : iIndepFun X μ)
    (hXm : ∀ i, Measurable (X i)) (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0) {r : ℝ} (hr1 : 1 ≤ r)
    (hr2 : r ≤ 2) (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ) (s : Finset ι) :
    ∫ ω, |∑ i ∈ s, X i ω| ^ r ∂μ ≤ 2 * ∑ i ∈ s, ∫ ω, |X i ω| ^ r ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by linarith : r ≠ 0)]
  | insert a s ha ih =>
    have hUm : Measurable fun ω => ∑ i ∈ s, X i ω := Finset.measurable_sum _ fun i _ => hXm i
    have hUY : IndepFun (fun ω => ∑ i ∈ s, X i ω) (X a) μ := by
      have h := hX.indepFun_finsetSum_of_notMem hXm ha
      convert h using 1
      funext ω; simp [Finset.sum_apply]
    have hUr : Integrable (fun ω => |∑ i ∈ s, X i ω| ^ r) μ := by
      refine Integrable.mono' ((integrable_finsetSum s fun i _ => hXr i).const_mul
        ((s.card : ℝ) ^ (r - 1))) ((continuous_abs.measurable.comp hUm).pow_const
          r).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact eq_B_6 s (fun i => X i ω) hr1
    have h := vbe_step hUm (hXm a) hUY (hX0 a) hr1 hr2 hUr (hXr a)
    calc ∫ ω, |∑ i ∈ insert a s, X i ω| ^ r ∂μ = ∫ ω, |∑ i ∈ s, X i ω + X a ω| ^ r ∂μ := by
          simp_rw [sum_insert ha, add_comm (X a _)]
      _ ≤ ∫ ω, |∑ i ∈ s, X i ω| ^ r ∂μ + 2 * ∫ ω, |X a ω| ^ r ∂μ := h
      _ ≤ 2 * ∑ i ∈ s, ∫ ω, |X i ω| ^ r ∂μ + 2 * ∫ ω, |X a ω| ^ r ∂μ := by linarith
      _ = 2 * ∑ i ∈ insert a s, ∫ ω, |X i ω| ^ r ∂μ := by rw [sum_insert ha]; ring

/-- Hansen, (B.42), p. 983, **von Bahr–Esseen inequality**: for independent `Xᵢ` with
`E Xᵢ = 0` and `0 < r ≤ 2` (with `E|Xᵢ|^r < ∞`), `E|∑ Xᵢ|^r ≤ 2 ∑ E|Xᵢ|^r`. -/
theorem eq_B_42 [Fintype ι] {X : ι → Ω → ℝ} (hX : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2)
    (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ) :
    ∫ ω, |∑ i, X i ω| ^ r ∂μ ≤ 2 * ∑ i, ∫ ω, |X i ω| ^ r ∂μ := by
  have := hX.isProbabilityMeasure
  rcases le_total r 1 with h1 | h1
  · -- the `c_r` inequality (B.5)
    have hsum : 0 ≤ ∑ i, ∫ ω, |X i ω| ^ r ∂μ :=
      sum_nonneg fun i _ => integral_nonneg fun ω => by positivity
    calc ∫ ω, |∑ i, X i ω| ^ r ∂μ ≤ ∫ ω, ∑ i, |X i ω| ^ r ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by positivity)
            (integrable_finsetSum _ fun i _ => hXr i)
            (Filter.Eventually.of_forall fun ω => eq_B_5 univ (fun i => X i ω) hr h1)
      _ = ∑ i, ∫ ω, |X i ω| ^ r ∂μ := integral_finsetSum _ fun i _ => hXr i
      _ ≤ 2 * ∑ i, ∫ ω, |X i ω| ^ r ∂μ := by linarith
  · exact vbe_sum hX hXm hX0 h1 hr2 hXr univ

end Econometrics.Inequalities

set_option linter.style.longLine false
#print axioms Econometrics.Inequalities.realnum_abs_add_le
#print axioms Econometrics.Inequalities.eq_B_1
#print axioms Econometrics.Inequalities.eq_B_2
#print axioms Econometrics.Inequalities.eq_B_2_concave
#print axioms Econometrics.Inequalities.eq_B_3
#print axioms Econometrics.Inequalities.eq_B_3_concave
#print axioms Econometrics.Inequalities.eq_B_4
#print axioms Econometrics.Inequalities.realnum_sum_rpow_le_one
#print axioms Econometrics.Inequalities.eq_B_8
#print axioms Econometrics.Inequalities.eq_B_5
#print axioms Econometrics.Inequalities.eq_B_6
#print axioms Econometrics.Inequalities.eq_B_7
#print axioms Econometrics.Inequalities.vectorsPNorm
#print axioms Econometrics.Inequalities.vectors_vnorm_eq_pnorm
#print axioms Econometrics.Inequalities.eq_B_9
#print axioms Econometrics.Inequalities.eq_B_10
#print axioms Econometrics.Inequalities.eq_B_11
#print axioms Econometrics.Inequalities.eq_B_12
#print axioms Econometrics.Inequalities.eq_B_13
#print axioms Econometrics.Inequalities.eq_B_14
#print axioms Econometrics.Inequalities.eq_B_15_frobenius
#print axioms Econometrics.Inequalities.eq_B_15_spectral
#print axioms Econometrics.Inequalities.eq_B_16_frobenius
#print axioms Econometrics.Inequalities.eq_B_16_spectral
#print axioms Econometrics.Inequalities.matrices_abs_eigenvalue_le
#print axioms Econometrics.Inequalities.eq_B_17
#print axioms Econometrics.Inequalities.eq_B_18
#print axioms Econometrics.Inequalities.eq_B_19
#print axioms Econometrics.Inequalities.eq_B_20
#print axioms Econometrics.Inequalities.matrices_sq_quad_bounds
#print axioms Econometrics.Inequalities.matrices_eigen_real_form
#print axioms Econometrics.Inequalities.eq_B_21
#print axioms Econometrics.Inequalities.eq_B_22
#print axioms Econometrics.Inequalities.eq_B_23
#print axioms Econometrics.Inequalities.eq_B_24
#print axioms Econometrics.Inequalities.eq_B_25
#print axioms Econometrics.Inequalities.eq_B_26
#print axioms Econometrics.Inequalities.eq_B_26_lintegral
#print axioms Econometrics.Inequalities.probability_convex_continuous
#print axioms Econometrics.Inequalities.eq_B_27
#print axioms Econometrics.Inequalities.eq_B_27_concave
#print axioms Econometrics.Inequalities.eq_B_28
#print axioms Econometrics.Inequalities.eq_B_28_concave
#print axioms Econometrics.Inequalities.probability_convexOn_abs_rpow
#print axioms Econometrics.Inequalities.eq_B_29
#print axioms Econometrics.Inequalities.eq_B_30
#print axioms Econometrics.Inequalities.probability_holder
#print axioms Econometrics.Inequalities.probability_minkowski
#print axioms Econometrics.Inequalities.probability_lyapunov
#print axioms Econometrics.Inequalities.probability_fnorm_nonneg
#print axioms Econometrics.Inequalities.probability_continuous_fnorm
#print axioms Econometrics.Inequalities.probability_fnorm_transpose
#print axioms Econometrics.Inequalities.eq_B_31
#print axioms Econometrics.Inequalities.eq_B_32
#print axioms Econometrics.Inequalities.eq_B_34
#print axioms Econometrics.Inequalities.eq_B_35
#print axioms Econometrics.Inequalities.eq_B_36
#print axioms Econometrics.Inequalities.eq_B_37
#print axioms Econometrics.Inequalities.eq_B_38
#print axioms Econometrics.Inequalities.eq_B_39
#print axioms Econometrics.Inequalities.mcsMoment
#print axioms Econometrics.Inequalities.mcs_integrable_mul
#print axioms Econometrics.Inequalities.mcs_moment_transpose
#print axioms Econometrics.Inequalities.mcs_memLp_mulVec
#print axioms Econometrics.Inequalities.mcs_moment_mulVec_left
#print axioms Econometrics.Inequalities.mcs_moment_mulVec_right
#print axioms Econometrics.Inequalities.mcs_moment_sub_left
#print axioms Econometrics.Inequalities.mcs_moment_sub_right
#print axioms Econometrics.Inequalities.mcs_moment_posSemidef
#print axioms Econometrics.Inequalities.mcs_moment_row_zero
#print axioms Econometrics.Inequalities.mcs_range
#print axioms Econometrics.Inequalities.eq_B_33
#print axioms Econometrics.Inequalities.radSign
#print axioms Econometrics.Inequalities.rad_sign_sq
#print axioms Econometrics.Inequalities.rad_abs_sign
#print axioms Econometrics.Inequalities.radAvg
#print axioms Econometrics.Inequalities.rad_card
#print axioms Econometrics.Inequalities.radAvg_const
#print axioms Econometrics.Inequalities.radAvg_mono
#print axioms Econometrics.Inequalities.radAvg_add
#print axioms Econometrics.Inequalities.radAvg_const_mul
#print axioms Econometrics.Inequalities.radAvg_sum
#print axioms Econometrics.Inequalities.radAvg_nonneg
#print axioms Econometrics.Inequalities.radAvg_prod
#print axioms Econometrics.Inequalities.radAvg_neg
#print axioms Econometrics.Inequalities.eq_B_66
#print axioms Econometrics.Inequalities.radAvg_exp_le
#print axioms Econometrics.Inequalities.radAvg_sq
#print axioms Econometrics.Inequalities.khintchineConst
#print axioms Econometrics.Inequalities.khintchineConst_pos
#print axioms Econometrics.Inequalities.rad_rpow_le_exp
#print axioms Econometrics.Inequalities.rad_abs_rpow_eq
#print axioms Econometrics.Inequalities.radAvg_khintchine
#print axioms Econometrics.Inequalities.rad_fin_nonempty
#print axioms Econometrics.Inequalities.radAvg_max_khintchine
#print axioms Econometrics.Inequalities.rademacher
#print axioms Econometrics.Inequalities.rademacher_apply
#print axioms Econometrics.Inequalities.rademacher_isProbabilityMeasure
#print axioms Econometrics.Inequalities.rademacher_singleton_one
#print axioms Econometrics.Inequalities.rademacher_singleton_neg_one
#print axioms Econometrics.Inequalities.rademacher_compl
#print axioms Econometrics.Inequalities.rademacher_integral
#print axioms Econometrics.Inequalities.rademacher_mgf
#print axioms Econometrics.Inequalities.rademacher_integral_eq_radAvg
#print axioms Econometrics.Inequalities.rademacher_pi_instance
#print axioms Econometrics.Inequalities.eq_B_43
#print axioms Econometrics.Inequalities.eq_B_45
#print axioms Econometrics.Inequalities.eq_B_45_le_two
#print axioms Econometrics.Inequalities.eq_B_46
#print axioms Econometrics.Inequalities.symm_integral_indep
#print axioms Econometrics.Inequalities.symm_convex_perturb
#print axioms Econometrics.Inequalities.symm_integrable_sum_rpow
#print axioms Econometrics.Inequalities.symm_integrable_sumsq_rpow
#print axioms Econometrics.Inequalities.symm_sign_bound
#print axioms Econometrics.Inequalities.mzConst
#print axioms Econometrics.Inequalities.mzConst_pos
#print axioms Econometrics.Inequalities.eq_B_47
#print axioms Econometrics.Inequalities.eq_B_44
#print axioms Econometrics.Inequalities.eq_B_48
#print axioms Econometrics.Inequalities.bernstein_exp_le
#print axioms Econometrics.Inequalities.bernstein_upper
#print axioms Econometrics.Inequalities.eq_B_40
#print axioms Econometrics.Inequalities.eq_B_41
#print axioms Econometrics.Inequalities.bernstein_exponent
#print axioms Econometrics.Inequalities.bernstein_printed_false
#print axioms Econometrics.Inequalities.maximalTrunc
#print axioms Econometrics.Inequalities.maximal_sum_trunc
#print axioms Econometrics.Inequalities.maximal_block_indep
#print axioms Econometrics.Inequalities.maximal_trunc_measurable
#print axioms Econometrics.Inequalities.maximalFirstPassageSet
#print axioms Econometrics.Inequalities.maximal_firstPassageSet_measurable
#print axioms Econometrics.Inequalities.maximalFirstPassage
#print axioms Econometrics.Inequalities.maximal_firstPassage_eq
#print axioms Econometrics.Inequalities.maximal_firstPassage_measurable
#print axioms Econometrics.Inequalities.maximal_firstPassage_disjoint
#print axioms Econometrics.Inequalities.maximal_iUnion_firstPassage
#print axioms Econometrics.Inequalities.maximal_sq_indicator_mono
#print axioms Econometrics.Inequalities.maximal_sq_sum
#print axioms Econometrics.Inequalities.eq_B_51
#print axioms Econometrics.Inequalities.eq_B_52
#print axioms Econometrics.Inequalities.ros_rpow_le
#print axioms Econometrics.Inequalities.ros_integrable_rpow
#print axioms Econometrics.Inequalities.rosMoment
#print axioms Econometrics.Inequalities.ros_moment_two
#print axioms Econometrics.Inequalities.ros_moment_nonneg
#print axioms Econometrics.Inequalities.ros_sq_sum
#print axioms Econometrics.Inequalities.ros_integrable_T
#print axioms Econometrics.Inequalities.ros_step
#print axioms Econometrics.Inequalities.ros_integral_T
#print axioms Econometrics.Inequalities.ros_base
#print axioms Econometrics.Inequalities.ros_interp
#print axioms Econometrics.Inequalities.ros_recursion
#print axioms Econometrics.Inequalities.rosConst
#print axioms Econometrics.Inequalities.rosConst_ge_one
#print axioms Econometrics.Inequalities.eq_B_50
#print axioms Econometrics.Inequalities.ros_printed_false
#print axioms Econometrics.Inequalities.wq_sum_moment
#print axioms Econometrics.Inequalities.wqInd
#print axioms Econometrics.Inequalities.wq_pair_avg
#print axioms Econometrics.Inequalities.wq_decouple
#print axioms Econometrics.Inequalities.wq_block_indep
#print axioms Econometrics.Inequalities.wq_integrable_quad
#print axioms Econometrics.Inequalities.wq_memLp_two
#print axioms Econometrics.Inequalities.wq_offdiag
#print axioms Econometrics.Inequalities.wq_radAvg_abs_rpow
#print axioms Econometrics.Inequalities.wq_lyapunov
#print axioms Econometrics.Inequalities.whittleQuadConst
#print axioms Econometrics.Inequalities.eq_B_49
#print axioms Econometrics.Inequalities.wq_printed_exponent_false
#print axioms Econometrics.Inequalities.eq_B_61
#print axioms Econometrics.Inequalities.eq_B_64
#print axioms Econometrics.Inequalities.vbePsi
#print axioms Econometrics.Inequalities.vbe_core
#print axioms Econometrics.Inequalities.vbe_pointwise
#print axioms Econometrics.Inequalities.vbe_step
#print axioms Econometrics.Inequalities.vbe_sum
#print axioms Econometrics.Inequalities.eq_B_42
