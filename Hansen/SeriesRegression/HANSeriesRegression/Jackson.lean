/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANSeriesRegression.Basics
import NumericalMethods.NIJacksonApprox
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Jackson's theorem (Theorem 20.1, polynomial case)

Hansen, *Econometrics* (2022), §20.8, Theorem 20.1 (p. 716), polynomial basis. The book does not
prove the theorem; it cites Lorentz (1986, Theorem 4.3) and Schumaker (2007, Theorem 3.12). This
module proves the polynomial case of
Theorem 20.1: if `m` is `C^α` on a compact interval `[a, b]` (so `m^{(α)}` is uniformly
continuous there), the best uniform approximation error of the power basis satisfies
`δ*_K = o(K^{−α})` (`theorem_20_1_poly`, with `δ*_K = deltaStar (powerBasis K) m [a, b]`).

Proof.
* Modulus of continuity `ω(f, δ)` on `[a, b]` (`jacksonOmega`): nonnegative, monotone,
  subadditive, `ω(f, λδ) ≤ (1 + λ) ω(f, δ)`, `ω(f, δ) → 0` as `δ → 0⁺` for continuous `f`
  (Heine–Cantor), and `ω(f, δ) ≤ δ · sup |f′|` (mean value theorem).
* Jackson's inequality for Lipschitz functions on `[−1, 1]` (degree `≤ n`, error
  `12(1 + π⁴)/π · M/n`) is Miao's `ni_jackson_lipschitz` (DynamicProgramming `NumericalMethods`,
  proved there with the Fejér–Jackson kernel); it is used, not re-proved.
* Lipschitz version on `[a, b]` by affine rescaling (`jackson_lipschitz`); the derivative step
  `E_n(f) ≤ (C (b − a)/(2n)) E_{n−1}(f′)` (`jackson_deriv_step`: subtract the antiderivative of
  the approximant of `f′`); iterating it `α` times from Weierstrass's theorem for `m^{(α)}` gives
  `n^α E_n(m) → 0` (`jackson_rate`) and hence `theorem_20_1_poly`.

Departures: the book's hypothesis "`m^{(α)}` uniformly continuous on a compact set `S`" is taken
as `ContDiffOn ℝ α m [a, b]` on a compact interval `a < b` (on a compact interval continuity
of `m^{(α)}` is uniform continuity). The spline cases are in `SplineApprox`.
-/

namespace Hansen.SeriesRegression

open Polynomial Real Filter Topology

/-- Hansen, Theorem 20.1, p. 716 (proof step): the modulus of continuity of `f` on `[a, b]`,
`ω(f, δ) = sup {|f x − f y| : x, y ∈ [a, b], |x − y| ≤ δ}` (`0` for an empty set). -/
noncomputable def jacksonOmega (f : ℝ → ℝ) (a b δ : ℝ) : ℝ :=
  sSup {e : ℝ | ∃ x ∈ Set.Icc a b, ∃ y ∈ Set.Icc a b, |x - y| ≤ δ ∧ e = |f x - f y|}

/-- Hansen, Theorem 20.1, p. 716 (proof step): `ω(f, δ) ≥ 0`. -/
theorem jackson_omega_nonneg (f : ℝ → ℝ) (a b δ : ℝ) : 0 ≤ jacksonOmega f a b δ :=
  Real.sSup_nonneg (by rintro _ ⟨x, -, y, -, -, rfl⟩; exact abs_nonneg _)

/-- Hansen, Theorem 20.1, p. 716 (proof step): a common bound on the oscillations bounds
`ω(f, δ)`. -/
theorem jackson_omega_le {f : ℝ → ℝ} {a b δ d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |x - y| ≤ δ → |f x - f y| ≤ d) :
    jacksonOmega f a b δ ≤ d :=
  Real.sSup_le (by rintro _ ⟨x, hx, y, hy, hxy, rfl⟩; exact h x hx y hy hxy) hd

/-- Hansen, Theorem 20.1, p. 716 (proof step): for `f` continuous on `[a, b]` the oscillation
set is bounded, and `|f x − f y| ≤ ω(f, δ)` whenever `x, y ∈ [a, b]`, `|x − y| ≤ δ`. -/
theorem jackson_abs_sub_le_omega {f : ℝ → ℝ} {a b δ : ℝ} (hf : ContinuousOn f (Set.Icc a b))
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : |x - y| ≤ δ) :
    |f x - f y| ≤ jacksonOmega f a b δ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf
  refine le_csSup ⟨2 * M, ?_⟩ ⟨x, hx, y, hy, hxy, rfl⟩
  rintro _ ⟨u, hu, v, hv, -, rfl⟩
  have h1 := hM u hu
  have h2 := hM v hv
  rw [Real.norm_eq_abs] at h1 h2
  calc |f u - f v| ≤ |f u| + |f v| := abs_sub _ _
    _ ≤ 2 * M := by linarith

/-- Hansen, Theorem 20.1, p. 716 (proof step): `ω(f, ·)` is monotone. -/
theorem jackson_omega_mono {f : ℝ → ℝ} {a b δ₁ δ₂ : ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (h : δ₁ ≤ δ₂) : jacksonOmega f a b δ₁ ≤ jacksonOmega f a b δ₂ :=
  jackson_omega_le (jackson_omega_nonneg f a b δ₂) fun _ hx _ hy hxy =>
    jackson_abs_sub_le_omega hf hx hy (hxy.trans h)

/-- Hansen, Theorem 20.1, p. 716 (proof step): `ω(f, 0) = 0`. -/
theorem jackson_omega_zero (f : ℝ → ℝ) (a b : ℝ) : jacksonOmega f a b 0 = 0 := by
  refine le_antisymm (jackson_omega_le le_rfl fun x _ y _ hxy => ?_)
    (jackson_omega_nonneg f a b 0)
  have : x = y := by
    have := abs_nonneg (x - y)
    have h0 : x - y = 0 := abs_eq_zero.mp (le_antisymm hxy this)
    linarith
  rw [this, sub_self, abs_zero]

/-- Hansen, Theorem 20.1, p. 716 (proof step): subadditivity
`ω(f, δ₁ + δ₂) ≤ ω(f, δ₁) + ω(f, δ₂)`. -/
theorem jackson_omega_add_le {f : ℝ → ℝ} {a b δ₁ δ₂ : ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (h₁ : 0 ≤ δ₁) :
    jacksonOmega f a b (δ₁ + δ₂) ≤ jacksonOmega f a b δ₁ + jacksonOmega f a b δ₂ := by
  have n₁ := jackson_omega_nonneg f a b δ₁
  have n₂ := jackson_omega_nonneg f a b δ₂
  refine jackson_omega_le (add_nonneg n₁ n₂) fun x hx y hy hxy => ?_
  rw [abs_le] at hxy
  rcases le_or_gt (y - x) δ₁ with hu | hu
  · rcases le_or_gt (-δ₁) (y - x) with hl | hl
    · have : |x - y| ≤ δ₁ := by rw [abs_le]; constructor <;> linarith
      linarith [jackson_abs_sub_le_omega hf hx hy this]
    · have hz : x - δ₁ ∈ Set.Icc a b := by
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      have e1 : |x - (x - δ₁)| ≤ δ₁ := by rw [abs_le]; constructor <;> linarith
      have e2 : |(x - δ₁) - y| ≤ δ₂ := by rw [abs_le]; constructor <;> linarith
      calc |f x - f y| ≤ |f x - f (x - δ₁)| + |f (x - δ₁) - f y| := abs_sub_le _ _ _
        _ ≤ _ := add_le_add (jackson_abs_sub_le_omega hf hx hz e1)
            (jackson_abs_sub_le_omega hf hz hy e2)
  · have hz : x + δ₁ ∈ Set.Icc a b := by
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have e1 : |x - (x + δ₁)| ≤ δ₁ := by rw [abs_le]; constructor <;> linarith
    have e2 : |(x + δ₁) - y| ≤ δ₂ := by rw [abs_le]; constructor <;> linarith
    calc |f x - f y| ≤ |f x - f (x + δ₁)| + |f (x + δ₁) - f y| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add (jackson_abs_sub_le_omega hf hx hz e1)
          (jackson_abs_sub_le_omega hf hz hy e2)

/-- Hansen, Theorem 20.1, p. 716 (proof step): `ω(f, kδ) ≤ k ω(f, δ)` for `k ∈ ℕ`. -/
theorem jackson_omega_nsmul_le {f : ℝ → ℝ} {a b δ : ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hδ : 0 ≤ δ) (k : ℕ) : jacksonOmega f a b (k * δ) ≤ k * jacksonOmega f a b δ := by
  induction k with
  | zero => simp [jackson_omega_zero]
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k * δ := mul_nonneg k.cast_nonneg hδ
    calc jacksonOmega f a b (((k + 1 : ℕ) : ℝ) * δ) = jacksonOmega f a b (k * δ + δ) := by
          push_cast; ring_nf
      _ ≤ jacksonOmega f a b (k * δ) + jacksonOmega f a b δ := jackson_omega_add_le hf hk
      _ ≤ k * jacksonOmega f a b δ + jacksonOmega f a b δ := by linarith
      _ = ((k + 1 : ℕ) : ℝ) * jacksonOmega f a b δ := by push_cast; ring

/-- Hansen, Theorem 20.1, p. 716 (proof step): `ω(f, λδ) ≤ (1 + λ) ω(f, δ)` for `λ, δ ≥ 0`. -/
theorem jackson_omega_mul_le {f : ℝ → ℝ} {a b δ l : ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hδ : 0 ≤ δ) (hl : 0 ≤ l) :
    jacksonOmega f a b (l * δ) ≤ (1 + l) * jacksonOmega f a b δ := by
  have h1 : l ≤ (⌈l⌉₊ : ℝ) := Nat.le_ceil l
  have h2 : (⌈l⌉₊ : ℝ) < l + 1 := Nat.ceil_lt_add_one hl
  have n := jackson_omega_nonneg f a b δ
  calc jacksonOmega f a b (l * δ) ≤ jacksonOmega f a b (⌈l⌉₊ * δ) :=
        jackson_omega_mono hf (mul_le_mul_of_nonneg_right h1 hδ)
    _ ≤ ⌈l⌉₊ * jacksonOmega f a b δ := jackson_omega_nsmul_le hf hδ _
    _ ≤ (1 + l) * jacksonOmega f a b δ := mul_le_mul_of_nonneg_right (by linarith) n

/-- Hansen, Theorem 20.1, p. 716 (proof step): for `f` continuous on `[a, b]` (hence uniformly
continuous), `ω(f, δ) → 0` as `δ → 0⁺`. -/
theorem jackson_omega_tendsto_zero {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    Tendsto (jacksonOmega f a b) (𝓝[>] 0) (𝓝 0) := by
  have hu := (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at hu
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η, hη, hη'⟩ := hu (ε / 2) (by linarith)
  refine ⟨η, hη, fun {δ} _ hδ => ?_⟩
  rw [Real.dist_eq, sub_zero] at hδ ⊢
  rw [abs_of_nonneg (jackson_omega_nonneg f a b δ)]
  have : jacksonOmega f a b δ ≤ ε / 2 := by
    refine jackson_omega_le (by linarith) fun x hx y hy hxy => ?_
    have := hη' x hx y hy (by rw [Real.dist_eq]; exact lt_of_le_of_lt hxy (by
      exact lt_of_le_of_lt (le_abs_self δ) hδ))
    rw [Real.dist_eq] at this
    exact this.le
  linarith

/-- Hansen, Theorem 20.1, p. 716 (proof step): if `f` has derivative `f'` within `[a, b]` with
`|f'| ≤ M` there, then `ω(f, δ) ≤ M δ` (mean value theorem). -/
theorem jackson_omega_le_of_hasDerivWithinAt {f f' : ℝ → ℝ} {a b M δ : ℝ} (hM : 0 ≤ M)
    (hδ : 0 ≤ δ) (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
    (hb : ∀ x ∈ Set.Icc a b, |f' x| ≤ M) : jacksonOmega f a b δ ≤ M * δ := by
  refine jackson_omega_le (mul_nonneg hM hδ) fun x hx y hy hxy => ?_
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hb (convex_Icc a b) hy hx
  simp only [Real.norm_eq_abs] at this
  exact this.trans (mul_le_mul_of_nonneg_left hxy hM)

/-- Hansen, Theorem 20.1, p. 716 (proof step): `ω(f, δ) ≤ δ · sup |f′|` for `f` differentiable
on `[a, b]`, with `f′ = derivWithin f [a, b]`. -/
theorem jackson_omega_le_mul_derivWithin {f : ℝ → ℝ} {a b M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hf : DifferentiableOn ℝ f (Set.Icc a b))
    (hb : ∀ x ∈ Set.Icc a b, |derivWithin f (Set.Icc a b) x| ≤ M) :
    jacksonOmega f a b δ ≤ δ * M := by
  rw [mul_comm]
  exact jackson_omega_le_of_hasDerivWithinAt hM hδ
    (fun x hx => (hf x hx).hasDerivWithinAt) hb

/-- Hansen, Theorem 20.1, p. 716: the constant of Jackson's inequality, Miao's
`ni_jacksonC = 12(1 + π⁴)/π` (DynamicProgramming `NumericalMethods`, `ni_jackson_lipschitz`). -/
noncomputable def jacksonConst : ℝ :=
  Miao.NumericalMethods.ni_jacksonC

/-- Hansen, Theorem 20.1, p. 716 (proof step): Jackson's inequality for Lipschitz functions on
`[a, b]` (affine rescaling of Miao's `ni_jackson_lipschitz`): if `|g x − g y| ≤ L|x − y|` on
`[a, b]`, then for `n ≥ 1` some polynomial of degree `≤ n` is within `C L (b − a)/(2n)` of `g`
on `[a, b]`. -/
theorem jackson_lipschitz {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ} {L : ℝ}
    (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |g x - g y| ≤ L * |x - y|) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ x ∈ Set.Icc a b,
      |g x - p.eval x| ≤ jacksonConst * (L * (b - a) / (2 * n)) := by
  have hba : 0 < b - a := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set φ : ℝ → ℝ := fun x => (a + b) / 2 + (b - a) / 2 * x with hφdef
  have hφ : Set.MapsTo φ (Set.Icc (-1) 1) (Set.Icc a b) := by
    intro x hx
    simp only [φ, Set.mem_Icc]
    constructor <;> nlinarith [hx.1, hx.2]
  have hlip' : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |(g ∘ φ) x - (g ∘ φ) y| ≤ L * (b - a) / 2 * |x - y| := by
    intro x hx y hy
    have h1 := hlip (φ x) (hφ hx) (φ y) (hφ hy)
    have e : |φ x - φ y| = (b - a) / 2 * |x - y| := by
      simp only [φ]
      rw [show (a + b) / 2 + (b - a) / 2 * x - ((a + b) / 2 + (b - a) / 2 * y) =
        (b - a) / 2 * (x - y) by ring, abs_mul, abs_of_pos (by linarith)]
    rw [e] at h1
    simp only [Function.comp_apply]
    linarith
  obtain ⟨q, hqdeg, hq⟩ := Miao.NumericalMethods.ni_jackson_lipschitz (g ∘ φ)
    (by positivity : 0 ≤ L * (b - a) / 2) hlip' hn
  refine ⟨q.comp (C (2 / (b - a)) * X + C (-(a + b) / (b - a))), ?_, fun y hy => ?_⟩
  · refine natDegree_comp_le.trans ?_
    have := Nat.mul_le_mul hqdeg (natDegree_linear_le (a := 2 / (b - a))
      (b := -(a + b) / (b - a)))
    simpa using this
  · set x := (2 * y - a - b) / (b - a) with hxdef
    have hx : x ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, le_div_iff₀ hba, div_le_iff₀ hba]
      constructor <;> linarith [hy.1, hy.2]
    have hφx : φ x = y := by
      simp only [φ, x]
      field_simp
      ring
    have hev : (C (2 / (b - a)) * X + C (-(a + b) / (b - a))).eval y = x := by
      simp only [eval_add, eval_mul, eval_C, eval_X, x]
      field_simp
      ring
    rw [eval_comp, hev]
    have h1 := hq x hx
    simp only [Function.comp_apply, hφx] at h1
    refine h1.trans (le_of_eq ?_)
    unfold jacksonConst
    field_simp

/-- Hansen, Theorem 20.1, p. 716 (proof step): the **derivative step**
`E_n(f) ≤ (C (b − a)/(2n)) E_{n−1}(f′)`. If `f` has derivative `f′` on `[a, b]` and a polynomial
`q` of degree `< n` satisfies `|f′ − q| ≤ e` there, then some polynomial of degree `≤ n` is within
`C e (b − a)/(2n)` of `f` (apply `jackson_lipschitz` to `f − Q` with `Q′ = q`). -/
theorem jackson_deriv_step {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x) {q : ℝ[X]}
    (hq : q.natDegree < n) {e : ℝ} (he : ∀ x ∈ Set.Icc a b, |f' x - q.eval x| ≤ e) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ x ∈ Set.Icc a b,
      |f x - p.eval x| ≤ jacksonConst * (e * (b - a) / (2 * n)) := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  have he0 : 0 ≤ e := (abs_nonneg _).trans (he a ha)
  set Q : ℝ[X] := ∑ i ∈ Finset.range n, C (q.coeff i / (i + 1)) * X ^ (i + 1) with hQdef
  have hQd : derivative Q = q := by
    rw [hQdef, derivative_sum]
    simp only [derivative_C_mul_X_pow, add_tsub_cancel_right]
    conv_rhs => rw [as_sum_range' q n hq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← C_mul_X_pow_eq_monomial]
    congr 2
    push_cast
    field_simp
  have hQdeg : Q.natDegree ≤ n := by
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    have := Finset.mem_range.mp hi
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  set h : ℝ → ℝ := fun x => f x - Q.eval x with hhdef
  have hh : ∀ x ∈ Set.Icc a b, HasDerivWithinAt h (f' x - q.eval x) (Set.Icc a b) x := by
    intro x hx
    have := (hf x hx).sub (Q.hasDerivWithinAt x (Set.Icc a b))
    rwa [hQd] at this
  have hlip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |h x - h y| ≤ e * |x - y| := by
    intro x hx y hy
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hh he (convex_Icc a b) hy hx
    simpa only [Real.norm_eq_abs] using this
  obtain ⟨r, hrdeg, hr⟩ := jackson_lipschitz hab hn he0 hlip
  refine ⟨Q + r, natDegree_add_le_of_degree_le hQdeg hrdeg, fun x hx => ?_⟩
  · have := hr x hx
    rw [eval_add]
    simp only [h] at this
    rwa [show f x - (Q.eval x + r.eval x) = f x - Q.eval x - r.eval x by ring]

/-- Hansen, Theorem 20.1, p. 716 (proof step): iterating the derivative step `α` times from
Weierstrass's theorem for `f^{(α)}`: if `f` is `C^α` on `[a, b]`, then for every `ε > 0`,
eventually in `n` some polynomial of degree `≤ n` satisfies `n^α |f − p| ≤ ε` on `[a, b]`. -/
theorem jackson_rate {a b : ℝ} (hab : a < b) (α : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ α f (Set.Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ p : ℝ[X], p.natDegree ≤ n ∧
      ∀ x ∈ Set.Icc a b, (n : ℝ) ^ α * |f x - p.eval x| ≤ ε := by
  induction α generalizing f ε with
  | zero =>
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b f hf.continuousOn ε hε
    refine ⟨p.natDegree, fun n hn => ⟨p, hn, fun x hx => ?_⟩⟩
    rw [pow_zero, one_mul, abs_sub_comm]
    exact (hp x hx).le
  | succ α ih =>
    have hs := uniqueDiffOn_Icc hab
    have hf' : ContDiffOn ℝ ((α : WithTop ℕ∞) + 1) f (Set.Icc a b) := by exact_mod_cast hf
    obtain ⟨hdiff, -, hd⟩ := (contDiffOn_succ_iff_derivWithin hs).mp hf'
    have hba : 0 < b - a := by linarith
    have hC : 0 < jacksonConst := Miao.NumericalMethods.ni_jacksonC_pos
    set D : ℝ := jacksonConst * (b - a) / 2 with hDdef
    have hD : 0 < D := by positivity
    set ε' : ℝ := ε / (2 ^ α * (D + 1)) with hε'def
    have hε' : 0 < ε' := by positivity
    obtain ⟨N₀, hN₀⟩ := ih hd hε'
    refine ⟨N₀ + 2, fun n hn => ?_⟩
    obtain ⟨q, hqdeg, hq⟩ := hN₀ (n - 1) (by omega)
    have hk : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
    have hnk : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    set k : ℝ := ((n - 1 : ℕ) : ℝ) with hkdef
    have hkα : 0 < k ^ α := by positivity
    set e : ℝ := ε' / k ^ α with hedef
    have he : ∀ x ∈ Set.Icc a b, |derivWithin f (Set.Icc a b) x - q.eval x| ≤ e := by
      intro x hx
      rw [hedef, le_div_iff₀ hkα, mul_comm]
      exact hq x hx
    obtain ⟨p, hpdeg, hp⟩ := jackson_deriv_step hab (by omega : 1 ≤ n)
      (fun x hx => (hdiff x hx).hasDerivWithinAt) (by omega) he
    refine ⟨p, hpdeg, fun x hx => ?_⟩
    have hn0 : (0 : ℝ) < n := by rw [hnk]; linarith
    have h1 : (n : ℝ) ^ (α + 1) * |f x - p.eval x| ≤
        (n : ℝ) ^ (α + 1) * (jacksonConst * (e * (b - a) / (2 * n))) :=
      mul_le_mul_of_nonneg_left (hp x hx) (by positivity)
    have h2 : (n : ℝ) ^ (α + 1) * (jacksonConst * (e * (b - a) / (2 * n))) =
        D * ε' * ((n : ℝ) ^ α / k ^ α) := by
      rw [hDdef, hedef, pow_succ]
      field_simp
    have h3 : (n : ℝ) ^ α / k ^ α ≤ 2 ^ α := by
      rw [div_le_iff₀ hkα, ← mul_pow]
      exact pow_le_pow_left₀ hn0.le (by linarith) α
    have h4 : D * ε' * 2 ^ α ≤ ε := by
      rw [hε'def]
      have : D * (ε / (2 ^ α * (D + 1))) * 2 ^ α = ε * (D / (D + 1)) := by
        field_simp
      rw [this]
      have : D / (D + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith
    have h5 : D * ε' * ((n : ℝ) ^ α / k ^ α) ≤ D * ε' * 2 ^ α :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith

/-- **Theorem 20.1** (Hansen, p. 716), polynomial case (Jackson's theorem; Lorentz 1986,
Thm 4.3; Schumaker 2007, Thm 3.12). If `m` is `α` times continuously differentiable on the
compact interval `[a, b]` (so `m^{(α)}` is uniformly continuous there), then the best uniform
approximation error of the power basis with `K` terms satisfies `δ*_K = o(K^{−α})`, i.e.
`K^α δ*_K → 0`. -/
theorem theorem_20_1_poly {a b : ℝ} (hab : a < b) {α : ℕ} {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ α m (Set.Icc a b)) :
    Tendsto (fun K : ℕ => (K : ℝ) ^ α * deltaStar (powerBasis K) m (Set.Icc a b)) atTop
      (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := jackson_rate hab α hm (ε := ε / (2 * 2 ^ α)) (by positivity)
  refine ⟨N + 2, fun K hK => ?_⟩
  obtain ⟨p, hpdeg, hp⟩ := hN (K - 1) (by omega)
  have hk : (1 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K - 1)
  have hKk : (K : ℝ) = ((K - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  set k : ℝ := ((K - 1 : ℕ) : ℝ) with hkdef
  have hkα : 0 < k ^ α := by positivity
  have hδ : deltaStar (powerBasis K) m (Set.Icc a b) ≤ ε / (2 * 2 ^ α) / k ^ α := by
    refine basics_deltaStar_powerBasis_le (by positivity) (p := p) (by omega) fun x hx => ?_
    rw [le_div_iff₀ hkα, mul_comm]
    exact hp x hx
  have h0 := deltaStar_nonneg (powerBasis K) m (Set.Icc a b)
  have hK0 : (0 : ℝ) ≤ K := K.cast_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have h1 : (K : ℝ) ^ α * deltaStar (powerBasis K) m (Set.Icc a b) ≤
      (K : ℝ) ^ α * (ε / (2 * 2 ^ α) / k ^ α) := mul_le_mul_of_nonneg_left hδ (by positivity)
  have h2 : (K : ℝ) ^ α ≤ 2 ^ α * k ^ α := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hK0 (by linarith) α
  have h3 : (K : ℝ) ^ α * (ε / (2 * 2 ^ α) / k ^ α) ≤ ε / 2 := by
    rw [show (K : ℝ) ^ α * (ε / (2 * 2 ^ α) / k ^ α) =
      (ε / (2 * 2 ^ α)) * ((K : ℝ) ^ α / k ^ α) by ring]
    have : (K : ℝ) ^ α / k ^ α ≤ 2 ^ α := by rw [div_le_iff₀ hkα]; exact h2
    calc (ε / (2 * 2 ^ α)) * ((K : ℝ) ^ α / k ^ α) ≤ (ε / (2 * 2 ^ α)) * 2 ^ α :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = ε / 2 := by field_simp
  linarith

end Hansen.SeriesRegression
