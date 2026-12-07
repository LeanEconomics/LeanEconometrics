import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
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
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.Deriv.Shift
import NumericalMethods.NILegendre
import NumericalMethods.NILaguerre
import NumericalMethods.NIHermite
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import HANConditionalExpectation.LinearProjection
import HANLeastSquaresAlgebra.Leverage
import EMFAsymptotics.StochasticOrder
import EMFAsymptotics.HeterogeneousCLT
import EMFInequalities.Matrices
import Mathlib.Probability.Moments.Variance
import EMFAsymptotics.Lindeberg
import EMFAsymptotics.Slutsky
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Series regression models (§§20.1–20.2, 20.8)

Hansen, *Econometrics* (2022), §20.1 (p. 707), §20.2 (p. 708) and §20.8 (pp. 715–716).

A linear series model is `m_K(x) = X_K(x)′β = β₁τ₁(x) + ⋯ + β_Kτ_K(x)` (20.4) for a basis
`X_K : S → ℝ^K` (`seriesFn`). The polynomial regression model of order `p` uses the power basis
`τⱼ(x) = x^{j−1}` with `K = p + 1` terms (`powerBasis`); its span is exactly the polynomials of
degree `< K` (`basics_powerBasis_dot_eq_eval`, `basics_exists_powerBasis_of_natDegree_lt`).

The best uniform approximation error (20.10) `δ*_K = inf_β sup_{x ∈ S} |m(x) − X_K(x)′β|` is
`deltaStar`, written as the infimum of the attainable uniform error bounds, so that it is
meaningful (and finite) for any `m` and basis: `deltaStar_le` (every attainable bound dominates
it), `deltaStar_nonneg`, and `basics_exists_le_deltaStar_add` (near-minimisers exist once some
bound is attainable). For the power basis an approximating polynomial of degree `< K` gives a
bound (`basics_deltaStar_powerBasis_le`).
-/

open Matrix Polynomial

namespace Hansen.SeriesRegression

/-- Hansen, (20.4), p. 707: the series approximation `m_K(x) = X_K(x)′β`. -/
def seriesFn {S : Type*} {K : ℕ} (b : S → Fin K → ℝ) (β : Fin K → ℝ) (x : S) : ℝ :=
  b x ⬝ᵥ β

/-- Hansen, §20.2, p. 708: the power basis `X_K(x) = (1, x, …, x^{K−1})′` of the polynomial
regression model of order `p = K − 1` (`τⱼ(x) = x^{j−1}`). -/
def powerBasis (K : ℕ) (x : ℝ) : Fin K → ℝ :=
  fun j => x ^ (j : ℕ)

/-- Hansen, (20.10), p. 715: the best uniform approximation error
`δ*_K = inf_β sup_{x ∈ A} |m(x) − X_K(x)′β|`, as the infimum of the attainable uniform bounds. -/
noncomputable def deltaStar {S : Type*} {K : ℕ} (b : S → Fin K → ℝ) (m : S → ℝ) (A : Set S) :
    ℝ :=
  sInf {d : ℝ | 0 ≤ d ∧ ∃ β : Fin K → ℝ, ∀ x ∈ A, |m x - b x ⬝ᵥ β| ≤ d}

/-- `δ*_K ≥ 0`. -/
theorem deltaStar_nonneg {S : Type*} {K : ℕ} (b : S → Fin K → ℝ) (m : S → ℝ) (A : Set S) :
    0 ≤ deltaStar b m A :=
  Real.sInf_nonneg fun _ hd => hd.1

/-- Hansen, (20.10), p. 715: every attainable uniform bound dominates `δ*_K`. -/
theorem deltaStar_le {S : Type*} {K : ℕ} {b : S → Fin K → ℝ} {m : S → ℝ} {A : Set S} {d : ℝ}
    (hd : 0 ≤ d) (β : Fin K → ℝ) (hβ : ∀ x ∈ A, |m x - b x ⬝ᵥ β| ≤ d) :
    deltaStar b m A ≤ d :=
  csInf_le ⟨0, fun _ he => he.1⟩ ⟨hd, β, hβ⟩

/-- Hansen, (20.8)–(20.10), p. 715: if some uniform bound is attainable, then for every `ε > 0`
there is a coefficient with uniform error at most `δ*_K + ε`. -/
theorem basics_exists_le_deltaStar_add {S : Type*} {K : ℕ} {b : S → Fin K → ℝ} {m : S → ℝ}
    {A : Set S} (hne : ∃ d, 0 ≤ d ∧ ∃ β : Fin K → ℝ, ∀ x ∈ A, |m x - b x ⬝ᵥ β| ≤ d) {ε : ℝ}
    (hε : 0 < ε) : ∃ β : Fin K → ℝ, ∀ x ∈ A, |m x - b x ⬝ᵥ β| ≤ deltaStar b m A + ε := by
  obtain ⟨d, hd⟩ := hne
  obtain ⟨d', ⟨_, β, hβ⟩, hlt⟩ := exists_lt_of_csInf_lt (s := {d : ℝ | 0 ≤ d ∧
    ∃ β : Fin K → ℝ, ∀ x ∈ A, |m x - b x ⬝ᵥ β| ≤ d}) ⟨d, hd⟩
    (lt_add_of_pos_right (deltaStar b m A) hε)
  exact ⟨β, fun x hx => (hβ x hx).trans hlt.le⟩

/-- Hansen, §20.2, p. 708: `X_K(x)′β = β₀ + β₁x + ⋯ + β_{K−1}x^{K−1}`, the evaluation of the
polynomial with coefficients `β`. -/
theorem basics_powerBasis_dot_eq_eval (K : ℕ) (β : Fin K → ℝ) (x : ℝ) :
    powerBasis K x ⬝ᵥ β = (∑ j : Fin K, C (β j) * X ^ (j : ℕ)).eval x := by
  simp only [dotProduct, powerBasis, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Hansen, §20.2, p. 708: every polynomial of degree `< K` is a power-series model
`X_K(x)′β`. -/
theorem basics_exists_powerBasis_of_natDegree_lt {K : ℕ} {p : ℝ[X]} (hp : p.natDegree < K) :
    ∃ β : Fin K → ℝ, ∀ x, powerBasis K x ⬝ᵥ β = p.eval x := by
  refine ⟨fun j => p.coeff j, fun x => ?_⟩
  rw [eval_eq_sum_range' hp, ← Fin.sum_univ_eq_sum_range (fun j => p.coeff j * x ^ j) K]
  simp only [dotProduct, powerBasis]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Hansen, (20.10), p. 715: a polynomial of degree `< K` within `d` of `m` on `A` bounds the
best uniform approximation error of the polynomial basis. -/
theorem basics_deltaStar_powerBasis_le {K : ℕ} {m : ℝ → ℝ} {A : Set ℝ} {d : ℝ} (hd : 0 ≤ d)
    {p : ℝ[X]} (hp : p.natDegree < K) (hpm : ∀ x ∈ A, |m x - p.eval x| ≤ d) :
    deltaStar (powerBasis K) m A ≤ d := by
  obtain ⟨β, hβ⟩ := basics_exists_powerBasis_of_natDegree_lt hp
  exact deltaStar_le hd β fun x hx => by rw [hβ x]; exact hpm x hx

/-- Hansen, §20.5, p. 711: the truncated power function `(x − τ)^p 1{x ≥ τ}`. -/
noncomputable def truncPow (p : ℕ) (τ x : ℝ) : ℝ :=
  if τ ≤ x then (x - τ) ^ p else 0

/-- Hansen, §20.5, p. 712: the spline basis of order `p` with knots `τ₁, …, τ_N`,
`X_K(x) = (1, x, …, x^p, (x − τ₁)^p 1{x ≥ τ₁}, …, (x − τ_N)^p 1{x ≥ τ_N})′`, with
`K = N + p + 1` terms. -/
noncomputable def splineBasis (p N : ℕ) (τ : Fin N → ℝ) (x : ℝ) : Fin (p + 1 + N) → ℝ :=
  Fin.append (powerBasis (p + 1) x) fun k => truncPow p (τ k) x

/-- Hansen, §20.5, p. 712: `N` evenly spaced knots `τ_k = a + (b − a)k/(N + 1)`, `k = 1, …, N`,
in `[a, b]` (uniform knot spacing). -/
noncomputable def uniformKnots (a b : ℝ) (N : ℕ) : Fin N → ℝ :=
  fun k => a + (b - a) * ((k : ℝ) + 1) / ((N : ℝ) + 1)

end Hansen.SeriesRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Stone–Weierstrass theorem in series form (20.7)

Hansen, *Econometrics* (2022), §20.8, (20.7), p. 715.

If `m` is continuous on a compact interval `[a, b]`, then for every `ε > 0`,
`inf_β sup_{x ∈ [a, b]} |m(x) − X_K(x)′β| ≤ ε` for all sufficiently large `K`, with the power
basis `X_K` (`eq_20_7`), and `δ*_K → 0` (`eq_20_7_tendsto`). Both are the case `α = 0` of
Theorem 20.1 (`theorem_20_1_poly`). Departure: the compact set `S` is a compact interval.
-/

open Filter Topology

namespace Hansen.SeriesRegression

/-- Hansen, (20.7), p. 715: for `m` continuous on `[a, b]`, `δ*_K → 0` for the polynomial
basis. -/
theorem eq_20_7_tendsto {a b : ℝ} (hab : a < b) {m : ℝ → ℝ}
    (hm : ContinuousOn m (Set.Icc a b)) :
    Tendsto (fun K : ℕ => deltaStar (powerBasis K) m (Set.Icc a b)) atTop (𝓝 0) := by
  have h := theorem_20_1_poly hab (α := 0) (contDiffOn_zero.mpr hm)
  simpa using h

/-- Hansen, (20.7), p. 715 (Stone–Weierstrass): if `m` is continuous on `[a, b]`, then for any
`ε > 0` there is `K₀` such that `inf_β sup_{x ∈ [a, b]} |m(x) − X_K(x)′β| ≤ ε` for `K ≥ K₀`. -/
theorem eq_20_7 {a b : ℝ} (hab : a < b) {m : ℝ → ℝ} (hm : ContinuousOn m (Set.Icc a b))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ K : ℕ in atTop, deltaStar (powerBasis K) m (Set.Icc a b) ≤ ε :=
  (eq_20_7_tendsto hab hm).eventually (ge_mem_nhds hε)

end Hansen.SeriesRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Spline approximation (Theorem 20.1, spline cases)

Hansen, *Econometrics* (2022), §20.5 (pp. 711–712) and §20.8, Theorem 20.1 (p. 716). The book
does not prove the spline cases; it cites Schumaker (2007, Thms 6.27 and 6.15). This module
proves them for the spline basis `splineBasis s N (uniformKnots a b N)` of order `s` with `N`
uniformly spaced knots in `[a, b]` (`K = N + s + 1` coefficients, `h = (b − a)/(N + 1)`):

* `theorem_20_1_spline`: if `m` is `C^α` on `[a, b]` and `α ≤ s`, then `K^α δ*_K → 0`
  (`δ*_K = o(K^{−α})`);
* `theorem_20_1_linear_spline`: if `m` is `C²` on `[a, b]`, the linear spline basis (`s = 1`)
  has `K² δ*_K ≤ C` for all `N` (`δ*_K = O(K^{−2})`).

Proof (the scheme of `Jackson.lean`, with splines in place of polynomials).
* Spline space `splapxIsSpline s N a b f` (agreement on `[a, b]` with some `X_K(x)′β`), closed
  under sums and scalar multiples; it contains the polynomials of degree `≤ s`, the truncated
  powers at the knots, at knots `≤ a` (polynomials on `[a, b]`) and, for `s ≥ 1`, at knots
  `≥ b` (zero on `[a, b]`), hence every truncated power on the extended grid `a + ℓh`, `ℓ ∈ ℤ`
  (`splapx_isSpline_grid`).
* Cardinal B-spline `B(w) = Δ^{s+1}_u (w − u)₊^s |_{u=0}` (forward differences, Mathlib's
  `fwdDiff`): `B = 0` off `[0, s + 1)`, `|B| ≤ 2^{s+1}(s + 1)^s`, and the partition of unity
  `∑ᵢ B(z − i) = (−1)^{s+1} s!` (telescoping `Δ^{s+1} = Δ ∘ Δ^s`, `Δ^s r^s = s!`).
* Zeroth order `splapx_zeroth`: for `g` continuous on `[a, b]` some spline is within
  `C_s ω(g, h)` of `g` (`s = 0`: step function by telescoping; `s ≥ 1`: the quasi-interpolant
  `∑ᵢ g(ξᵢ) B((x − a)/h + s − i)` with at most `s + 1` active terms).
* Derivative step `splapx_deriv_step`: `E^{S_{r+1}}(f) ≤ C_{r+1} h E^{S_r}(f′)`; the
  antiderivative of a spline of order `r` is a spline of order `r + 1` with the same knots and
  right derivative `q` (`splapx_antideriv`), and a function with right derivative bounded by `e`
  has `ω(·, h) ≤ e h`.
* Iteration `splapx_rate`: `(N + 1)^α E^{S_s}(f) → 0` for `f ∈ C^α`, `α ≤ s`.

Also: smoothness of truncated powers (`splapx_truncPow_continuous`,
`splapx_truncPow_hasDerivAt`, `splapx_truncPow_contDiff`: `(x − τ)₊^s` is `C^{s−1}` for
`s ≥ 1`) and the first-order bound `splapx_first_order` (`E^{S_s}(f) ≤ C_s h sup |f′|`).

Departures: as in `Jackson.lean`, "`m^{(α)}` uniformly continuous on a compact set `S`" is taken
as `ContDiffOn ℝ α m [a, b]` on a compact interval `a < b`; the rates are stated along the knot
count `N` with `K = N + s + 1`. The constants (`splapxConst`) are crude and not optimised.
-/

namespace Hansen.SeriesRegression

open Polynomial Filter Topology Matrix

/-- Hansen, §20.5, p. 712: `f` is a spline of order `s` with `N` uniform knots on `[a, b]`:
it coincides on `[a, b]` with `X_K(x)′β` for the spline basis `X_K` (`K = s + 1 + N`). -/
def splapxIsSpline (s N : ℕ) (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ β : Fin (s + 1 + N) → ℝ, ∀ x ∈ Set.Icc a b, f x = splineBasis s N (uniformKnots a b N) x ⬝ᵥ β

/-- Hansen, §20.5, p. 712: `X_K(x)′β = ∑ⱼ βⱼ xʲ + ∑ₖ β_{p+1+k} (x − τₖ)^p 1{x ≥ τₖ}`. -/
theorem splapx_splineBasis_dot (p N : ℕ) (τ : Fin N → ℝ) (x : ℝ) (β : Fin (p + 1 + N) → ℝ) :
    splineBasis p N τ x ⬝ᵥ β = ∑ j : Fin (p + 1), x ^ (j : ℕ) * β (Fin.castAdd N j) +
      ∑ k : Fin N, truncPow p (τ k) x * β (Fin.natAdd (p + 1) k) := by
  simp only [splineBasis, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    powerBasis]

/-- Hansen, (20.10), p. 715: a spline within `d` of `m` on `[a, b]` bounds the best uniform
approximation error of the spline basis. -/
theorem splapx_deltaStar_le {s N : ℕ} {a b d : ℝ} {m S : ℝ → ℝ} (hd : 0 ≤ d)
    (hS : splapxIsSpline s N a b S) (hmS : ∀ x ∈ Set.Icc a b, |m x - S x| ≤ d) :
    deltaStar (splineBasis s N (uniformKnots a b N)) m (Set.Icc a b) ≤ d := by
  obtain ⟨β, hβ⟩ := hS
  exact deltaStar_le hd β fun x hx => by rw [← hβ x hx]; exact hmS x hx

/-- Hansen, §20.5, p. 712 (spline space): agreement on `[a, b]` preserves being a spline. -/
theorem splapx_isSpline_congr {s N : ℕ} {a b : ℝ} {f g : ℝ → ℝ} (hf : splapxIsSpline s N a b f)
    (h : ∀ x ∈ Set.Icc a b, f x = g x) : splapxIsSpline s N a b g := by
  obtain ⟨β, hβ⟩ := hf
  exact ⟨β, fun x hx => (h x hx).symm.trans (hβ x hx)⟩

/-- Hansen, §20.5, p. 712 (spline space): the zero function is a spline. -/
theorem splapx_isSpline_zero (s N : ℕ) (a b : ℝ) : splapxIsSpline s N a b fun _ => 0 :=
  ⟨0, fun x _ => by rw [dotProduct_zero]⟩

/-- Hansen, §20.5, p. 712 (spline space): sums of splines are splines. -/
theorem splapx_isSpline_add {s N : ℕ} {a b : ℝ} {f g : ℝ → ℝ} (hf : splapxIsSpline s N a b f)
    (hg : splapxIsSpline s N a b g) : splapxIsSpline s N a b fun x => f x + g x := by
  obtain ⟨β, hβ⟩ := hf
  obtain ⟨γ, hγ⟩ := hg
  exact ⟨β + γ, fun x hx => by
    change f x + g x = _
    rw [hβ x hx, hγ x hx, dotProduct_add]⟩

/-- Hansen, §20.5, p. 712 (spline space): scalar multiples of splines are splines. -/
theorem splapx_isSpline_const_mul {s N : ℕ} {a b : ℝ} {f : ℝ → ℝ} (c : ℝ)
    (hf : splapxIsSpline s N a b f) : splapxIsSpline s N a b fun x => c * f x := by
  obtain ⟨β, hβ⟩ := hf
  exact ⟨c • β, fun x hx => by
    change c * f x = _
    rw [hβ x hx, dotProduct_smul, smul_eq_mul]⟩

/-- Hansen, §20.5, p. 712 (spline space): finite sums of splines are splines. -/
theorem splapx_isSpline_sum {s N : ℕ} {a b : ℝ} {ι : Type*} (t : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ t, splapxIsSpline s N a b (F i)) :
    splapxIsSpline s N a b fun x => ∑ i ∈ t, F i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using splapx_isSpline_zero s N a b
  | insert i t hi ih =>
    have h := splapx_isSpline_add (hF i (Finset.mem_insert_self i t))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))
    exact splapx_isSpline_congr h fun x _ => by rw [Finset.sum_insert hi]

/-- Hansen, §20.5, p. 712 (spline space): polynomials of degree `≤ s` are splines of
order `s`. -/
theorem splapx_isSpline_poly {s N : ℕ} {a b : ℝ} {P : ℝ[X]} (hP : P.natDegree ≤ s) :
    splapxIsSpline s N a b fun x => P.eval x := by
  obtain ⟨β, hβ⟩ := basics_exists_powerBasis_of_natDegree_lt (K := s + 1) (p := P) (by omega)
  refine ⟨Fin.append β 0, fun x _ => ?_⟩
  change P.eval x = _
  rw [← hβ x]
  simp only [splineBasis, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]

/-- Hansen, §20.5, p. 712 (spline space): each truncated power `(x − τₖ)^s 1{x ≥ τₖ}` at a
knot is a spline. -/
theorem splapx_isSpline_knot {s N : ℕ} {a b : ℝ} (k : Fin N) :
    splapxIsSpline s N a b (truncPow s (uniformKnots a b N k)) := by
  classical
  refine ⟨Fin.append 0 (Pi.single k 1), fun x _ => ?_⟩
  rw [splapx_splineBasis_dot]
  simp [Fin.append_left, Fin.append_right, Pi.single_apply]

/-- Hansen, §20.5, p. 712: the uniform knots are `τₖ = a + (k + 1) h`, `h = (b − a)/(N + 1)`. -/
theorem splapx_uniformKnots_eq (a b : ℝ) (N : ℕ) (k : Fin N) :
    uniformKnots a b N k = a + ((k : ℕ) + 1 : ℝ) * ((b - a) / ((N : ℝ) + 1)) := by
  unfold uniformKnots
  ring

/-- Hansen, §20.5, p. 712 (spline space): a truncated power with knot `t ≤ a` is the
polynomial `(x − t)^s` on `[a, b]`, hence a spline. -/
theorem splapx_isSpline_truncPow_of_le {s N : ℕ} {a b t : ℝ} (ht : t ≤ a) :
    splapxIsSpline s N a b (truncPow s t) := by
  refine splapx_isSpline_congr (splapx_isSpline_poly (P := (X - C t) ^ s) ?_) fun x hx => ?_
  · exact natDegree_pow_le.trans (by rw [natDegree_X_sub_C, mul_one])
  · have : t ≤ x := ht.trans hx.1
    simp [truncPow, this]

/-- Hansen, §20.5, p. 712 (spline space): for `s ≥ 1` a truncated power with knot `t ≥ b`
vanishes on `[a, b]`, hence is a spline. -/
theorem splapx_isSpline_truncPow_of_ge {s N : ℕ} {a b t : ℝ} (hs : 1 ≤ s) (ht : b ≤ t) :
    splapxIsSpline s N a b (truncPow s t) := by
  refine splapx_isSpline_congr (splapx_isSpline_zero s N a b) fun x hx => ?_
  unfold truncPow
  split_ifs with h
  · have : x - t = 0 := by linarith [hx.2]
    rw [this, zero_pow (by omega)]
  · rfl

/-- Hansen, §20.5, p. 712 (spline space): for `s ≥ 1` every truncated power with a knot on the
extended grid `a + ℓh`, `ℓ ∈ ℤ`, is a spline on `[a, b]`. -/
theorem splapx_isSpline_grid {s N : ℕ} {a b : ℝ} (hs : 1 ≤ s) (hab : a < b) (ℓ : ℤ) :
    splapxIsSpline s N a b (truncPow s (a + ℓ * ((b - a) / ((N : ℝ) + 1)))) := by
  have hh : 0 < (b - a) / ((N : ℝ) + 1) := div_pos (by linarith) (by positivity)
  rcases le_or_gt ℓ 0 with hl | hl
  · refine splapx_isSpline_truncPow_of_le ?_
    have : (ℓ : ℝ) ≤ 0 := by exact_mod_cast hl
    nlinarith
  · rcases le_or_gt ℓ N with hl2 | hl2
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, ℓ = n + 1 := ⟨(ℓ - 1).toNat, by omega⟩
      have hk := splapx_isSpline_knot (s := s) (a := a) (b := b) (⟨n, by omega⟩ : Fin N)
      rw [splapx_uniformKnots_eq] at hk
      convert hk using 3
      push_cast
      ring
    · refine splapx_isSpline_truncPow_of_ge hs ?_
      have h1 : (N : ℝ) + 1 ≤ ℓ := by exact_mod_cast hl2
      have h2 : ((N : ℝ) + 1) * ((b - a) / ((N : ℝ) + 1)) = b - a := by field_simp
      nlinarith

/-! ### Forward differences of truncated powers and the cardinal B-spline -/

/-- Hansen, Theorem 20.1, p. 716 (proof step): `Δⁿ f(y)` (step `1`) only depends on
`f(y), f(y + 1), …, f(y + n)`. -/
theorem splapx_fwdDiff_congr {f g : ℝ → ℝ} {n : ℕ} {y : ℝ}
    (h : ∀ k : ℕ, k ≤ n → f (y + k) = g (y + k)) :
    (fwdDiff (1 : ℝ))^[n] f y = (fwdDiff (1 : ℝ))^[n] g y := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [nsmul_eq_mul, mul_one, h k (by have := Finset.mem_range.mp hk; omega)]

/-- Hansen, Theorem 20.1, p. 716 (proof step): `Δⁿ_u (w − u)₊^s` vanishes at `u = y > w`. -/
theorem splapx_fwdDiff_truncPow_of_lt {s n : ℕ} {y w : ℝ} (h : w < y) :
    (fwdDiff (1 : ℝ))^[n] (fun u => truncPow s u w) y = 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : ¬ y + (k : ℝ) ≤ w := by
    rw [not_le]
    linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  simp only [nsmul_eq_mul, mul_one, truncPow, this, ite_false, smul_zero]

/-- Hansen, Theorem 20.1, p. 716 (proof step): for `n ≤ w`, `Δⁿ_u (w − u)₊^s` at `u = 0` is
`(−1)^s Δⁿ (r ↦ r^s)(−w)` (all knots lie left of `w`). -/
theorem splapx_fwdDiff_truncPow_of_le {s n : ℕ} {w : ℝ} (h : (n : ℝ) ≤ w) :
    (fwdDiff (1 : ℝ))^[n] (fun u => truncPow s u w) 0 =
      (-1) ^ s * (fwdDiff (1 : ℝ))^[n] (fun r => r ^ s) (-w) := by
  rw [splapx_fwdDiff_congr (g := (-1 : ℝ) ^ s • fun r => (r + -w) ^ s)]
  · rw [fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    have := fwdDiff_iter_comp_add (1 : ℝ) (fun r : ℝ => r ^ s) (-w) n 0
    rw [zero_add] at this
    exact this
  · intro k hk
    have hkw : (0 : ℝ) + k ≤ w := by
      rw [zero_add]; exact (by exact_mod_cast hk : (k : ℝ) ≤ n).trans h
    simp only [truncPow, hkw, ite_true, Pi.smul_apply, smul_eq_mul]
    rw [← mul_pow]
    congr 1
    ring

/-- Hansen, Theorem 20.1, p. 716 (proof step): the cardinal B-spline of order `s` (degree `s`,
knots `0, 1, …, s + 1`), up to the factor `(−1)^{s+1} s!`:
`B(w) = Δ^{s+1}_u (w − u)₊^s |_{u=0} = ∑ₖ (−1)^{s+1−k} C(s+1, k) (w − k)₊^s`. -/
noncomputable def splapxB (s : ℕ) (w : ℝ) : ℝ :=
  (fwdDiff (1 : ℝ))^[s + 1] (fun u => truncPow s u w) 0

/-- Hansen, Theorem 20.1, p. 716 (proof step): `B(w) = 0` for `w < 0`. -/
theorem splapx_B_of_neg {s : ℕ} {w : ℝ} (hw : w < 0) : splapxB s w = 0 :=
  splapx_fwdDiff_truncPow_of_lt hw

/-- Hansen, Theorem 20.1, p. 716 (proof step): `B(w) = 0` for `w ≥ s + 1` (the `(s+1)`-th
difference of a polynomial of degree `s` vanishes). -/
theorem splapx_B_of_ge {s : ℕ} {w : ℝ} (hw : (s : ℝ) + 1 ≤ w) : splapxB s w = 0 := by
  unfold splapxB
  rw [splapx_fwdDiff_truncPow_of_le (by push_cast; exact hw),
    fwdDiff_iter_pow_eq_zero_of_lt (by omega : s < s + 1)]
  simp

/-- Hansen, Theorem 20.1, p. 716 (proof step): `|B(w)| ≤ 2^{s+1} (s + 1)^s` for `w ≤ s + 1`. -/
theorem splapx_abs_B_le {s : ℕ} {w : ℝ} (h1 : w ≤ (s : ℝ) + 1) :
    |splapxB s w| ≤ 2 ^ (s + 1) * ((s : ℝ) + 1) ^ s := by
  unfold splapxB
  rw [fwdDiff_iter_eq_sum_shift]
  have hT : ∀ k : ℕ, |truncPow s (0 + k • (1 : ℝ)) w| ≤ ((s : ℝ) + 1) ^ s := by
    intro k
    unfold truncPow
    split_ifs with hk
    · rw [abs_of_nonneg (pow_nonneg (by linarith) s)]
      have : (0 : ℝ) ≤ k • (1 : ℝ) := by rw [nsmul_eq_mul, mul_one]; exact k.cast_nonneg
      exact pow_le_pow_left₀ (by linarith) (by linarith) s
    · rw [abs_zero]; positivity
  calc |∑ k ∈ Finset.range (s + 1 + 1), ((-1 : ℤ) ^ (s + 1 - k) * ((s + 1).choose k : ℤ)) •
        truncPow s (0 + k • (1 : ℝ)) w|
      ≤ ∑ k ∈ Finset.range (s + 1 + 1), |((-1 : ℤ) ^ (s + 1 - k) * ((s + 1).choose k : ℤ)) •
        truncPow s (0 + k • (1 : ℝ)) w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (s + 1 + 1), ((s + 1).choose k : ℝ) * ((s : ℝ) + 1) ^ s := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [zsmul_eq_mul, abs_mul]
        have : |(((-1 : ℤ) ^ (s + 1 - k) * ((s + 1).choose k : ℤ) : ℤ) : ℝ)| =
            ((s + 1).choose k : ℝ) := by
          push_cast
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
        rw [this]
        exact mul_le_mul_of_nonneg_left (hT k) (Nat.cast_nonneg _)
    _ = 2 ^ (s + 1) * ((s : ℝ) + 1) ^ s := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose (s + 1)

/-- Hansen, Theorem 20.1, p. 716 (proof step): shifting the argument of `B` shifts the knots:
`B(z − i) = Δ^{s+1}_u (z − u)₊^s |_{u=i}`. -/
theorem splapx_B_shift (s : ℕ) (z : ℝ) (i : ℕ) :
    splapxB s (z - i) = (fwdDiff (1 : ℝ))^[s + 1] (fun u => truncPow s u z) i := by
  unfold splapxB
  have : (fun u => truncPow s u (z - i)) = fun u => (fun v => truncPow s v z) (u + i) := by
    funext u
    unfold truncPow
    have e : (u ≤ z - i) ↔ (u + i ≤ z) := le_sub_iff_add_le
    simp only [e]
    split_ifs
    · ring
    · rfl
  rw [this]
  have := fwdDiff_iter_comp_add (1 : ℝ) (fun v => truncPow s v z) (i : ℝ) (s + 1) 0
  rw [zero_add] at this
  exact this

/-- Hansen, Theorem 20.1, p. 716 (proof step): **partition of unity** of the translates of the
cardinal B-spline, `∑_{i<M} B(z − i) = (−1)^{s+1} s!` for `s ≤ z < M` (telescoping of
`Δ^{s+1} = Δ ∘ Δ^s`, and `Δ^s (r ↦ r^s) = s!`). -/
theorem splapx_B_sum {s : ℕ} {z : ℝ} (hz : (s : ℝ) ≤ z) {M : ℕ} (hM : z < M) :
    ∑ i ∈ Finset.range M, splapxB s (z - i) = (-1) ^ (s + 1) * (s.factorial : ℝ) := by
  set φ : ℝ → ℝ := fun u => truncPow s u z with hφ
  have step : ∀ i : ℕ, splapxB s (z - i) =
      (fwdDiff (1 : ℝ))^[s] φ ((i + 1 : ℕ) : ℝ) - (fwdDiff (1 : ℝ))^[s] φ (i : ℝ) := by
    intro i
    rw [splapx_B_shift, Function.iterate_succ_apply']
    simp only [fwdDiff]
    push_cast
    rfl
  rw [Finset.sum_congr rfl fun i _ => step i,
    Finset.sum_range_sub (fun i : ℕ => (fwdDiff (1 : ℝ))^[s] φ (i : ℝ))]
  simp only [Nat.cast_zero]
  rw [splapx_fwdDiff_truncPow_of_lt hM, splapx_fwdDiff_truncPow_of_le hz,
    fwdDiff_iter_eq_factorial]
  simp only [Pi.natCast_apply]
  ring

/-! ### Zeroth-order approximation `E(g) ≤ C ω(g, h)` -/

/-- Hansen, Theorem 20.1, p. 716 (proof step): step functions (`s = 0`). For `g` continuous on
`[a, b]`, the step function equal to `g(a + jh)` on the `j`-th cell is a spline of order `0`
(`g(a) + ∑ₖ (g(τₖ) − g(τₖ − h)) 1{x ≥ τₖ}`) within `ω(g, h)` of `g`, `h = (b − a)/(N + 1)`. -/
theorem splapx_zeroth_zero {a b : ℝ} (hab : a < b) (N : ℕ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    ∃ S : ℝ → ℝ, splapxIsSpline 0 N a b S ∧ ∀ x ∈ Set.Icc a b,
      |g x - S x| ≤ jacksonOmega g a b ((b - a) / ((N : ℝ) + 1)) := by
  set h := (b - a) / ((N : ℝ) + 1) with hhdef
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hh : 0 < h := div_pos (by linarith) hN
  have hNh : ((N : ℝ) + 1) * h = b - a := by rw [hhdef]; field_simp
  set G : ℕ → ℝ := fun j => g (a + j * h) with hG
  refine ⟨fun x => g a + ∑ k : Fin N, (G ((k : ℕ) + 1) - G k) *
    truncPow 0 (uniformKnots a b N k) x, ?_, fun x hx => ?_⟩
  · refine splapx_isSpline_add ?_ (splapx_isSpline_sum _ _ fun k _ =>
      splapx_isSpline_const_mul _ (splapx_isSpline_knot k))
    exact splapx_isSpline_congr (splapx_isSpline_poly (P := C (g a)) (by simp))
      fun x _ => by simp
  · set y := (x - a) / h with hydef
    have hy0 : 0 ≤ y := div_nonneg (by linarith [hx.1]) hh.le
    have hyh : y * h = x - a := by rw [hydef]; field_simp
    have hyN : y ≤ (N : ℝ) + 1 := by
      rw [hydef, div_le_iff₀ hh, hNh]; linarith [hx.2]
    set F := ⌊y⌋₊ with hFdef
    set j := min N F with hjdef
    have hjN : j ≤ N := min_le_left _ _
    have hjF : j ≤ F := min_le_right _ _
    have hind : ∀ k : Fin N, truncPow 0 (uniformKnots a b N k) x =
        if (k : ℕ) < j then 1 else 0 := by
      intro k
      have e : uniformKnots a b N k ≤ x ↔ (k : ℕ) < j := by
        rw [splapx_uniformKnots_eq]
        constructor
        · intro h1
          have h2 : ((k : ℕ) + 1 : ℝ) ≤ y := by
            rw [hydef, le_div_iff₀ hh]; linarith
          have h3 : (k : ℕ) + 1 ≤ F := Nat.le_floor (by exact_mod_cast h2)
          have := k.2
          omega
        · intro h1
          have h2 : (k : ℕ) + 1 ≤ F := by omega
          have h3 : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ y := (Nat.le_floor_iff hy0).mp h2
          push_cast at h3
          nlinarith
      simp only [truncPow, pow_zero, e]
    have hsum : ∑ k : Fin N, (G ((k : ℕ) + 1) - G k) * truncPow 0 (uniformKnots a b N k) x =
        G j - G 0 := by
      simp only [hind, mul_ite, mul_one, mul_zero]
      rw [Fin.sum_univ_eq_sum_range (fun k => if k < j then G (k + 1) - G k else 0) N,
        ← Finset.sum_filter]
      have : (Finset.range N).filter (· < j) = Finset.range j := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [this, Finset.sum_range_sub]
    beta_reduce
    rw [hsum]
    have hG0 : G 0 = g a := by simp [hG]
    rw [hG0, show g a + (G j - g a) = G j by ring]
    have hjy : (j : ℝ) ≤ y := (Nat.cast_le.mpr hjF).trans (Nat.floor_le hy0)
    have hyj : y ≤ (j : ℝ) + 1 := by
      have h1 : y < (F : ℝ) + 1 := Nat.lt_floor_add_one y
      by_cases hNF : N ≤ F
      · rw [hjdef, min_eq_left hNF]; exact hyN
      · rw [hjdef, min_eq_right (by omega)]; exact h1.le
    have hjN' : (j : ℝ) ≤ N := by exact_mod_cast hjN
    have hmem : a + (j : ℝ) * h ∈ Set.Icc a b := by
      constructor
      · nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
      · nlinarith
    refine jackson_abs_sub_le_omega hg hx hmem ?_
    rw [abs_le]
    constructor <;> nlinarith

/-- Hansen, Theorem 20.1, p. 716 (proof step): the constant
`C_s = (s + 2)(s + 1) 2^{s+1} (s + 1)^s` of the zeroth-order spline bound. -/
noncomputable def splapxConst (s : ℕ) : ℝ :=
  ((s : ℝ) + 2) * ((s : ℝ) + 1) * (2 ^ (s + 1) * ((s : ℝ) + 1) ^ s)

/-- Hansen, Theorem 20.1, p. 716 (proof step): `C_s ≥ 1`. -/
theorem splapx_one_le_const (s : ℕ) : 1 ≤ splapxConst s := by
  unfold splapxConst
  have h0 : (0 : ℝ) ≤ s := s.cast_nonneg
  have h1 : (1 : ℝ) ≤ (s : ℝ) + 2 := by linarith
  have h2 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith
  have h3 : (1 : ℝ) ≤ 2 ^ (s + 1) := one_le_pow₀ (by norm_num)
  have h4 : (1 : ℝ) ≤ ((s : ℝ) + 1) ^ s := one_le_pow₀ h2
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2)
    (one_le_mul_of_one_le_of_one_le h3 h4)

/-- Hansen, Theorem 20.1, p. 716 (proof step): rescaling a truncated power,
`(((x − a)/h + c) − u)₊^s = h^{−s} (x − (a + (u − c)h))₊^s` for `h > 0`. -/
theorem splapx_truncPow_scale (s : ℕ) {h : ℝ} (hh : 0 < h) (a c u x : ℝ) :
    truncPow s u ((x - a) / h + c) = (h ^ s)⁻¹ * truncPow s (a + (u - c) * h) x := by
  have e : (u ≤ (x - a) / h + c) ↔ (a + (u - c) * h ≤ x) := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hh]
    constructor <;> intro <;> linarith
  unfold truncPow
  simp only [e]
  split_ifs
  · rw [show (x - a) / h + c - u = (x - (a + (u - c) * h)) / h by field_simp; ring, div_pow,
      div_eq_inv_mul]
  · rw [mul_zero]

/-- Hansen, Theorem 20.1, p. 716 (proof step): for `s ≥ 1` the translate
`x ↦ B((x − a)/h + s − i)` of the cardinal B-spline (knots `a + (i − s + k)h`, `k ≤ s + 1`) is a
spline on `[a, b]` (its exterior knots give polynomials or zero there). -/
theorem splapx_isSpline_B {s N : ℕ} {a b : ℝ} (hs : 1 ≤ s) (hab : a < b) (i : ℕ) :
    splapxIsSpline s N a b fun x => splapxB s ((x - a) / ((b - a) / ((N : ℝ) + 1)) + s - i) := by
  set h := (b - a) / ((N : ℝ) + 1) with hhdef
  have hh : 0 < h := div_pos (by linarith) (by positivity)
  have e : ∀ x, splapxB s ((x - a) / h + s - i) = ∑ k ∈ Finset.range (s + 1 + 1),
      (((-1 : ℤ) ^ (s + 1 - k) * ((s + 1).choose k : ℤ) : ℤ) : ℝ) *
        ((h ^ s)⁻¹ * truncPow s (a + (((k : ℤ) + i - s : ℤ) : ℝ) * h) x) := by
    intro x
    unfold splapxB
    rw [fwdDiff_iter_eq_sum_shift]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zsmul_eq_mul]
    congr 1
    rw [nsmul_eq_mul, mul_one, zero_add, add_sub_assoc, splapx_truncPow_scale s hh]
    congr 3
    push_cast
    ring
  refine splapx_isSpline_congr (splapx_isSpline_sum _ _ fun k _ =>
    splapx_isSpline_const_mul _ (splapx_isSpline_const_mul _ (splapx_isSpline_grid hs hab _)))
    fun x _ => (e x).symm

/-- Hansen, Theorem 20.1, p. 716 (proof step; Schumaker 2007, Thm 6.27 with `q = 0`): for
`s ≥ 1` and `g` continuous on `[a, b]`, the quasi-interpolant
`∑ᵢ g(ξᵢ) B((x − a)/h + s − i)/((−1)^{s+1} s!)` (B-splines on the uniform grid extended by `s`
knots on each side, `ξᵢ` the clamped left knot) is a spline of order `s` within `C_s ω(g, h)`
of `g` (partition of unity, support of `B` in `[0, s + 1]`, at most `s + 1` active terms). -/
theorem splapx_zeroth_pos {a b : ℝ} (hab : a < b) {s : ℕ} (hs : 1 ≤ s) (N : ℕ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    ∃ S : ℝ → ℝ, splapxIsSpline s N a b S ∧ ∀ x ∈ Set.Icc a b,
      |g x - S x| ≤ splapxConst s * jacksonOmega g a b ((b - a) / ((N : ℝ) + 1)) := by
  set h := (b - a) / ((N : ℝ) + 1) with hhdef
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hh : 0 < h := div_pos (by linarith) hN
  have hNh : ((N : ℝ) + 1) * h = b - a := by rw [hhdef]; field_simp
  set σ : ℝ := (-1) ^ (s + 1) * (s.factorial : ℝ) with hσdef
  have hσ : 1 ≤ |σ| := by
    rw [hσdef, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    exact_mod_cast Nat.factorial_pos s
  have hσ0 : σ ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hσ
    linarith
  set M := N + s + 2 with hMdef
  set ξ : ℕ → ℝ := fun i => a + max 0 ((i : ℝ) - s) * h with hξ
  refine ⟨fun x => ∑ i ∈ Finset.range M, g (ξ i) / σ * splapxB s ((x - a) / h + s - i),
    splapx_isSpline_sum _ _ fun i _ =>
      splapx_isSpline_const_mul _ (splapx_isSpline_B hs hab i), fun x hx => ?_⟩
  set z := (x - a) / h + s with hzdef
  have hxa : x - a = (z - s) * h := by rw [hzdef]; field_simp; ring
  have hz0 : (s : ℝ) ≤ z := by
    have : 0 ≤ (x - a) / h := div_nonneg (by linarith [hx.1]) hh.le
    linarith
  have hz1 : z ≤ N + s + 1 := by
    have : (x - a) / h ≤ (N : ℝ) + 1 := by rw [div_le_iff₀ hh, hNh]; linarith [hx.2]
    linarith
  have hzM : z < (M : ℝ) := by rw [hMdef]; push_cast; linarith
  have hpart : ∑ i ∈ Finset.range M, splapxB s (z - i) = σ := splapx_B_sum hz0 hzM
  have herr : g x - ∑ i ∈ Finset.range M, g (ξ i) / σ * splapxB s (z - i) =
      ∑ i ∈ Finset.range M, (g x - g (ξ i)) * splapxB s (z - i) / σ := by
    have hgx : g x = ∑ i ∈ Finset.range M, g x * splapxB s (z - i) / σ := by
      rw [← Finset.sum_div, ← Finset.mul_sum, hpart, mul_div_assoc, div_self hσ0, mul_one]
    conv_lhs => rw [hgx]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [herr]
  set F := ⌊z⌋₊ with hFdef
  have hF1 : (F : ℝ) ≤ z := Nat.floor_le (by linarith [(s.cast_nonneg : (0 : ℝ) ≤ s)])
  have hF2 : z < (F : ℝ) + 1 := Nat.lt_floor_add_one z
  have hsF : s ≤ F := Nat.le_floor hz0
  have hFN : F ≤ N + s + 1 := by
    have : (F : ℝ) ≤ ((N + s + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  set W := Finset.Icc (F - s) F with hW
  have hWM : W ⊆ Finset.range M := fun i hi => by
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  have hout : ∀ i ∈ Finset.range M, i ∉ W → (g x - g (ξ i)) * splapxB s (z - i) / σ = 0 := by
    intro i _ hi
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
    rcases hi with hi | hi
    · have h2 : ((i + s + 1 : ℕ) : ℝ) ≤ F := by exact_mod_cast (by omega : i + s + 1 ≤ F)
      push_cast at h2
      rw [splapx_B_of_ge (by linarith), mul_zero, zero_div]
    · have h2 : ((F + 1 : ℕ) : ℝ) ≤ i := by exact_mod_cast hi
      push_cast at h2
      rw [splapx_B_of_neg (by linarith), mul_zero, zero_div]
  rw [← Finset.sum_subset hWM hout]
  set ω := jacksonOmega g a b h with hω
  have hterm : ∀ i ∈ W, |(g x - g (ξ i)) * splapxB s (z - i) / σ| ≤
      ((s : ℝ) + 2) * ω * (2 ^ (s + 1) * ((s : ℝ) + 1) ^ s) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hi1 : (F : ℝ) ≤ i + s := by exact_mod_cast (by omega : F ≤ i + s)
    have hi2 : (i : ℝ) ≤ F := by exact_mod_cast hi.2
    have hzi1 : z - i ≤ s + 1 := by linarith
    have hm1 : (i : ℝ) - s ≤ max 0 ((i : ℝ) - s) := le_max_right _ _
    have hm2 : max 0 ((i : ℝ) - s) ≤ z - s := max_le (by linarith) (by linarith)
    have hm0 : 0 ≤ max 0 ((i : ℝ) - s) := le_max_left _ _
    have hξmem : ξ i ∈ Set.Icc a b := by
      have hm3 : max 0 ((i : ℝ) - s) ≤ (N : ℝ) + 1 := hm2.trans (by linarith)
      constructor
      · simp only [hξ]; nlinarith
      · simp only [hξ]; nlinarith
    have hdist : |x - ξ i| ≤ ((s : ℝ) + 1) * h := by
      rw [show x - ξ i = (x - a) - max 0 ((i : ℝ) - s) * h by simp only [hξ]; ring, hxa,
        show (z - s) * h - max 0 ((i : ℝ) - s) * h = (z - s - max 0 ((i : ℝ) - s)) * h by ring,
        abs_of_nonneg (mul_nonneg (by linarith) hh.le)]
      exact mul_le_mul_of_nonneg_right (by linarith) hh.le
    have hg' : |g x - g (ξ i)| ≤ ((s : ℝ) + 2) * ω := by
      have h1 := jackson_abs_sub_le_omega hg hx hξmem hdist
      have h2 := jackson_omega_mul_le hg hh.le (by positivity : (0 : ℝ) ≤ (s : ℝ) + 1)
      have h3 : (1 + ((s : ℝ) + 1)) * ω = ((s : ℝ) + 2) * ω := by ring
      linarith
    have hBb := splapx_abs_B_le (s := s) hzi1
    rw [abs_div, abs_mul]
    calc |g x - g (ξ i)| * |splapxB s (z - i)| / |σ| ≤ |g x - g (ξ i)| * |splapxB s (z - i)| :=
          div_le_self (by positivity) hσ
      _ ≤ _ := mul_le_mul hg' hBb (abs_nonneg _)
          (mul_nonneg (by positivity) (jackson_omega_nonneg g a b h))
  calc |∑ i ∈ W, (g x - g (ξ i)) * splapxB s (z - i) / σ|
      ≤ ∑ i ∈ W, |(g x - g (ξ i)) * splapxB s (z - i) / σ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ W, ((s : ℝ) + 2) * ω * (2 ^ (s + 1) * ((s : ℝ) + 1) ^ s) :=
        Finset.sum_le_sum hterm
    _ = splapxConst s * ω := by
        rw [Finset.sum_const, nsmul_eq_mul, hW, Nat.card_Icc, splapxConst]
        have : F + 1 - (F - s) = s + 1 := by omega
        rw [this]
        push_cast
        ring

/-- Hansen, Theorem 20.1, p. 716 (proof step; Schumaker 2007, Thm 6.27 with `q = 0`):
**zeroth-order bound**. For every order `s` and `g` continuous on `[a, b]`, some spline of order
`s` with `N` uniform knots is within `C_s ω(g, h)` of `g`, `h = (b − a)/(N + 1)`. -/
theorem splapx_zeroth {a b : ℝ} (hab : a < b) (s N : ℕ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    ∃ S : ℝ → ℝ, splapxIsSpline s N a b S ∧ ∀ x ∈ Set.Icc a b,
      |g x - S x| ≤ splapxConst s * jacksonOmega g a b ((b - a) / ((N : ℝ) + 1)) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · obtain ⟨S, hS, hb⟩ := splapx_zeroth_zero hab N hg
    exact ⟨S, hS, fun x hx => (hb x hx).trans
      (le_mul_of_one_le_left (jackson_omega_nonneg _ _ _ _) (splapx_one_le_const 0))⟩
  · exact splapx_zeroth_pos hab hs N hg

/-! ### Smoothness of truncated powers and antiderivatives of splines -/

/-- Hansen, §20.5, p. 711: `(x − τ)₊^{r+1}` has right derivative `(r + 1)(x − τ)₊^r` at
every `x` (for `r = 0` this is the right derivative `1{x ≥ τ}` of `(x − τ)₊`). -/
theorem splapx_truncPow_hasDerivWithinAt_Ici (r : ℕ) (τ x : ℝ) :
    HasDerivWithinAt (truncPow (r + 1) τ) (((r : ℝ) + 1) * truncPow r τ x) (Set.Ici x) x := by
  rcases lt_or_ge x τ with h | h
  · have hev : truncPow (r + 1) τ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy
      simp [truncPow, not_le.mpr (Set.mem_Iio.mp hy)]
    have h0 : truncPow r τ x = 0 := by simp [truncPow, not_le.mpr h]
    rw [h0, mul_zero]
    exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).hasDerivWithinAt
  · have hd := (hasDerivAt_pow (r + 1) (x - τ)).comp_sub_const x τ
    have hv : ((r + 1 : ℕ) : ℝ) * (x - τ) ^ (r + 1 - 1) = ((r : ℝ) + 1) * truncPow r τ x := by
      simp [truncPow, h]
    rw [hv] at hd
    refine hd.hasDerivWithinAt.congr (fun y hy => ?_) ?_
    · simp [truncPow, h.trans (Set.mem_Ici.mp hy)]
    · simp [truncPow, h]

/-- Hansen, §20.5, p. 711: for order `r + 1 ≥ 1` the truncated power `(x − τ)₊^{r+1}` is
continuous. -/
theorem splapx_truncPow_continuous (r : ℕ) (τ : ℝ) : Continuous (truncPow (r + 1) τ) := by
  have e : truncPow (r + 1) τ = fun x => if τ ≤ x then (x - τ) ^ (r + 1) else 0 := rfl
  rw [e]
  refine Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id
    fun x hx => ?_
  rw [hx, sub_self, zero_pow (by omega)]

/-- Hansen, §20.5, p. 711: for order `r + 2 ≥ 2` the truncated power `(x − τ)₊^{r+2}` is
differentiable everywhere (also at the knot) with derivative `(r + 2)(x − τ)₊^{r+1}`. -/
theorem splapx_truncPow_hasDerivAt (r : ℕ) (τ x : ℝ) :
    HasDerivAt (truncPow (r + 2) τ) (((r : ℝ) + 2) * truncPow (r + 1) τ x) x := by
  rcases lt_trichotomy x τ with h | h | h
  · have hev : truncPow (r + 2) τ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy
      simp [truncPow, not_le.mpr (Set.mem_Iio.mp hy)]
    have h0 : truncPow (r + 1) τ x = 0 := by simp [truncPow, not_le.mpr h]
    rw [h0, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · subst h
    have hR := splapx_truncPow_hasDerivWithinAt_Ici (r + 1) x x
    have hc : ((r + 1 : ℕ) : ℝ) + 1 = (r : ℝ) + 2 := by push_cast; ring
    rw [hc] at hR
    have h0 : truncPow (r + 1) x x = 0 := by simp [truncPow]
    have hL : HasDerivWithinAt (truncPow (r + 2) x) (((r : ℝ) + 2) * truncPow (r + 1) x x)
        (Set.Iic x) x := by
      rw [h0, mul_zero]
      refine (hasDerivWithinAt_const x (Set.Iic x) (0 : ℝ)).congr (fun y hy => ?_) ?_
      · unfold truncPow
        split_ifs with h1
        · rw [le_antisymm (Set.mem_Iic.mp hy) h1, sub_self, zero_pow (by omega)]
        · rfl
      · simp [truncPow]
    have := hL.union hR
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
  · have hev : truncPow (r + 2) τ =ᶠ[𝓝 x] fun y => (y - τ) ^ (r + 2) := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      simp [truncPow, (Set.mem_Ioi.mp hy).le]
    have hd := (hasDerivAt_pow (r + 2) (x - τ)).comp_sub_const x τ
    have hv : ((r + 2 : ℕ) : ℝ) * (x - τ) ^ (r + 2 - 1) = ((r : ℝ) + 2) * truncPow (r + 1) τ x := by
      simp [truncPow, h.le]
    rw [hv] at hd
    exact hd.congr_of_eventuallyEq hev

/-- Hansen, §20.5, p. 711: the truncated power of order `s = r + 1 ≥ 1` is `C^{s−1}`:
`(x − τ)₊^{r+1}` is `r` times continuously differentiable on `ℝ`. -/
theorem splapx_truncPow_contDiff (r : ℕ) (τ : ℝ) : ContDiff ℝ r (truncPow (r + 1) τ) := by
  induction r with
  | zero => exact contDiff_zero.mpr (splapx_truncPow_continuous 0 τ)
  | succ r ih =>
    have hd : deriv (truncPow (r + 2) τ) = fun x => ((r : ℝ) + 2) * truncPow (r + 1) τ x :=
      funext fun x => (splapx_truncPow_hasDerivAt r τ x).deriv
    have : ContDiff ℝ ((r : WithTop ℕ∞) + 1) (truncPow (r + 2) τ) := by
      rw [contDiff_succ_iff_deriv]
      refine ⟨fun x => (splapx_truncPow_hasDerivAt r τ x).differentiableAt, by simp, ?_⟩
      rw [hd]
      exact contDiff_const.mul ih
    exact_mod_cast this

/-- Hansen, §20.5, p. 712 (spline space): the antiderivative of a spline of order `r` is a
spline of order `r + 1` with the same knots: if `q = X_K(x)′β` on `[a, b]` then
`Q(x) = ∑ⱼ βⱼ x^{j+1}/(j + 1) + ∑ₖ β_{r+1+k} (x − τₖ)₊^{r+1}/(r + 1)` is a continuous spline of
order `r + 1` with right derivative `q(x)` at every `x ∈ [a, b]`. -/
theorem splapx_antideriv {r N : ℕ} {a b : ℝ} {q : ℝ → ℝ} (hq : splapxIsSpline r N a b q) :
    ∃ Q : ℝ → ℝ, splapxIsSpline (r + 1) N a b Q ∧ Continuous Q ∧
      ∀ x ∈ Set.Icc a b, HasDerivWithinAt Q (q x) (Set.Ici x) x := by
  obtain ⟨β, hβ⟩ := hq
  refine ⟨fun x => ∑ j : Fin (r + 1), β (Fin.castAdd N j) / ((j : ℕ) + 1 : ℝ) *
      x ^ ((j : ℕ) + 1) + ∑ k : Fin N, β (Fin.natAdd (r + 1) k) / ((r : ℝ) + 1) *
      truncPow (r + 1) (uniformKnots a b N k) x, ?_, ?_, ?_⟩
  · refine splapx_isSpline_add (splapx_isSpline_sum _ _ fun j _ =>
      splapx_isSpline_const_mul _ ?_) (splapx_isSpline_sum _ _ fun k _ =>
        splapx_isSpline_const_mul _ (splapx_isSpline_knot k))
    exact splapx_isSpline_congr (splapx_isSpline_poly (P := X ^ ((j : ℕ) + 1))
      (by rw [natDegree_X_pow]; omega)) fun x _ => by simp
  · exact (continuous_finsetSum _ fun j _ => by fun_prop).add
      (continuous_finsetSum _ fun k _ => continuous_const.mul (splapx_truncPow_continuous r _))
  · intro x hx
    rw [hβ x hx, splapx_splineBasis_dot]
    refine HasDerivWithinAt.add (HasDerivWithinAt.fun_sum fun j _ => ?_)
      (HasDerivWithinAt.fun_sum fun k _ => ?_)
    · have := ((hasDerivAt_pow ((j : ℕ) + 1) x).const_mul
        (β (Fin.castAdd N j) / ((j : ℕ) + 1 : ℝ))).hasDerivWithinAt (s := Set.Ici x)
      convert this using 1
      rw [Nat.add_sub_cancel]
      push_cast
      field_simp
    · have := (splapx_truncPow_hasDerivWithinAt_Ici r (uniformKnots a b N k) x).const_mul
        (β (Fin.natAdd (r + 1) k) / ((r : ℝ) + 1))
      convert this using 1
      field_simp

/-! ### The derivative step and the rate -/

/-- Hansen, Theorem 20.1, p. 716 (proof step): if `F` is continuous on `[a, b]` with right
derivative `F'` on `[a, b)` and `|F'| ≤ e` there, then `ω(F, δ) ≤ e δ`. -/
theorem splapx_omega_le_of_right_deriv {F F' : ℝ → ℝ} {a b e δ : ℝ} (he : 0 ≤ e) (hδ : 0 ≤ δ)
    (hc : ContinuousOn F (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ico a b, HasDerivWithinAt F (F' x) (Set.Ici x) x)
    (hb : ∀ x ∈ Set.Ico a b, |F' x| ≤ e) : jacksonOmega F a b δ ≤ e * δ := by
  have key : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, y ≤ x → |F x - F y| ≤ e * (x - y) := by
    intro x hx y hy hyx
    have := norm_image_sub_le_of_norm_deriv_right_le_segment (a := y) (b := b) (f := F)
      (f' := F') (C := e) (hc.mono (Set.Icc_subset_Icc hy.1 le_rfl))
      (fun t ht => hd t ⟨hy.1.trans ht.1, ht.2⟩)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hb t ⟨hy.1.trans ht.1, ht.2⟩) x ⟨hyx, hx.2⟩
    rwa [Real.norm_eq_abs] at this
  refine jackson_omega_le (mul_nonneg he hδ) fun x hx y hy hxy => ?_
  rw [abs_le] at hxy
  rcases le_total y x with h | h
  · exact (key x hx y hy h).trans (mul_le_mul_of_nonneg_left (by linarith) he)
  · rw [abs_sub_comm]
    exact (key y hy x hx h).trans (mul_le_mul_of_nonneg_left (by linarith) he)

/-- Hansen, Theorem 20.1, p. 716 (proof step; Schumaker 2007, Thm 6.27): the **derivative
step** `E^{S_{r+1}}(f) ≤ C_{r+1} h E^{S_r}(f′)`. If `f` has derivative `f′` on `[a, b]` and a
spline `q` of order `r` satisfies `|f′ − q| ≤ e` there, then some spline of order `r + 1` (same
knots) is within `C_{r+1} e h` of `f` (subtract the antiderivative of `q` and apply the
zeroth-order bound to the `e`-Lipschitz remainder). -/
theorem splapx_deriv_step {a b : ℝ} (hab : a < b) (r N : ℕ) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x) {q : ℝ → ℝ}
    (hq : splapxIsSpline r N a b q) {e : ℝ} (he : ∀ x ∈ Set.Icc a b, |f' x - q x| ≤ e) :
    ∃ S : ℝ → ℝ, splapxIsSpline (r + 1) N a b S ∧ ∀ x ∈ Set.Icc a b,
      |f x - S x| ≤ splapxConst (r + 1) * (e * ((b - a) / ((N : ℝ) + 1))) := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  have he0 : 0 ≤ e := (abs_nonneg _).trans (he a ha)
  have hh : 0 ≤ (b - a) / ((N : ℝ) + 1) := div_nonneg (by linarith) (by positivity)
  obtain ⟨Q, hQ, hQc, hQd⟩ := splapx_antideriv hq
  set F : ℝ → ℝ := fun x => f x - Q x with hFdef
  have hFc : ContinuousOn F (Set.Icc a b) := fun x hx =>
    (hf x hx).continuousWithinAt.sub hQc.continuousAt.continuousWithinAt
  have hFd : ∀ x ∈ Set.Ico a b, HasDerivWithinAt F (f' x - q x) (Set.Ici x) x := by
    intro x hx
    have hxI : x ∈ Set.Icc a b := Set.Ico_subset_Icc_self hx
    have hnhds : Set.Icc a b ∈ 𝓝[≥] x :=
      Filter.mem_of_superset (Icc_mem_nhdsGE hx.2) (Set.Icc_subset_Icc_left hx.1)
    exact ((hf x hxI).mono_of_mem_nhdsWithin hnhds).sub (hQd x hxI)
  have hω := splapx_omega_le_of_right_deriv he0 hh hFc hFd
    (fun x hx => he x (Set.Ico_subset_Icc_self hx))
  obtain ⟨R, hR, hRb⟩ := splapx_zeroth hab (r + 1) N hFc
  refine ⟨fun x => Q x + R x, splapx_isSpline_add hQ hR, fun x hx => ?_⟩
  have e1 : f x - (Q x + R x) = F x - R x := by simp only [hFdef]; ring
  rw [e1]
  exact (hRb x hx).trans (mul_le_mul_of_nonneg_left hω
    (zero_le_one.trans (splapx_one_le_const _)))

/-- Hansen, Theorem 20.1, p. 716 (proof step): **first-order bound**. If `f` has derivative
`f′` on `[a, b]` with `|f′| ≤ L`, then some spline of order `s` with `N` uniform knots is
within `C_s L h` of `f`, `h = (b − a)/(N + 1)`. -/
theorem splapx_first_order {a b : ℝ} (hab : a < b) (s N : ℕ) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x) {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ x ∈ Set.Icc a b, |f' x| ≤ L) :
    ∃ S : ℝ → ℝ, splapxIsSpline s N a b S ∧ ∀ x ∈ Set.Icc a b,
      |f x - S x| ≤ splapxConst s * (L * ((b - a) / ((N : ℝ) + 1))) := by
  have hh : 0 ≤ (b - a) / ((N : ℝ) + 1) := div_nonneg (by linarith) (by positivity)
  obtain ⟨S, hS, hSb⟩ := splapx_zeroth hab s N fun x hx => (hf x hx).continuousWithinAt
  refine ⟨S, hS, fun x hx => (hSb x hx).trans (mul_le_mul_of_nonneg_left ?_
    (zero_le_one.trans (splapx_one_le_const _)))⟩
  exact jackson_omega_le_of_hasDerivWithinAt hL hh hf hb

/-- Hansen, Theorem 20.1, p. 716 (proof step): iterating the derivative step `α ≤ s` times
from the zeroth-order bound for `f^{(α)}`: if `f` is `C^α` on `[a, b]` and `α ≤ s`, then for
every `ε > 0`, eventually in `N` some spline of order `s` with `N` uniform knots satisfies
`(N + 1)^α |f − S| ≤ ε` on `[a, b]`. -/
theorem splapx_rate {a b : ℝ} (hab : a < b) (α : ℕ) :
    ∀ s : ℕ, α ≤ s → ∀ {f : ℝ → ℝ}, ContDiffOn ℝ α f (Set.Icc a b) → ∀ {ε : ℝ}, 0 < ε →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ S : ℝ → ℝ, splapxIsSpline s N a b S ∧
        ∀ x ∈ Set.Icc a b, ((N : ℝ) + 1) ^ α * |f x - S x| ≤ ε := by
  induction α with
  | zero =>
    intro s _ f hf ε hε
    have hlim : Tendsto (fun N : ℕ => (b - a) / ((N : ℝ) + 1)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun N => ?_⟩
      · exact tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      · exact Set.mem_Ioi.mpr (div_pos (by linarith) (by positivity))
    have ht := ((jackson_omega_tendsto_zero hf.continuousOn).comp hlim).const_mul
      (splapxConst s)
    rw [mul_zero] at ht
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨S, hS, hSb⟩ := splapx_zeroth hab s N hf.continuousOn
    refine ⟨S, hS, fun x hx => ?_⟩
    rw [pow_zero, one_mul]
    exact ((hSb x hx).trans_lt (hN₀ N hN)).le
  | succ α ih =>
    intro s hs f hf ε hε
    obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
    have hsu := uniqueDiffOn_Icc hab
    have hf' : ContDiffOn ℝ ((α : WithTop ℕ∞) + 1) f (Set.Icc a b) := by exact_mod_cast hf
    obtain ⟨hdiff, -, hd⟩ := (contDiffOn_succ_iff_derivWithin hsu).mp hf'
    have hba : 0 < b - a := by linarith
    set D : ℝ := splapxConst (r + 1) * (b - a) with hDdef
    have hD : 0 < D := mul_pos (zero_lt_one.trans_le (splapx_one_le_const _)) hba
    set ε' : ℝ := ε / (D + 1) with hε'def
    have hε' : 0 < ε' := by positivity
    obtain ⟨N₀, hN₀⟩ := ih r (by omega) hd hε'
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨q, hq, hqb⟩ := hN₀ N hN
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hNα : 0 < ((N : ℝ) + 1) ^ α := by positivity
    set e : ℝ := ε' / ((N : ℝ) + 1) ^ α with hedef
    have he : ∀ x ∈ Set.Icc a b, |derivWithin f (Set.Icc a b) x - q x| ≤ e := by
      intro x hx
      rw [hedef, le_div_iff₀ hNα, mul_comm]
      exact hqb x hx
    obtain ⟨S, hS, hSb⟩ := splapx_deriv_step hab r N
      (fun x hx => (hdiff x hx).hasDerivWithinAt) hq he
    refine ⟨S, hS, fun x hx => ?_⟩
    have h1 : ((N : ℝ) + 1) ^ (α + 1) * |f x - S x| ≤ ((N : ℝ) + 1) ^ (α + 1) *
        (splapxConst (r + 1) * (e * ((b - a) / ((N : ℝ) + 1)))) :=
      mul_le_mul_of_nonneg_left (hSb x hx) (by positivity)
    have h2 : ((N : ℝ) + 1) ^ (α + 1) *
        (splapxConst (r + 1) * (e * ((b - a) / ((N : ℝ) + 1)))) = D * ε' := by
      rw [hDdef, hedef, pow_succ]
      field_simp
    have h3 : D * ε' ≤ ε := by
      rw [hε'def, mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    linarith

/-- **Theorem 20.1** (Hansen, p. 716), spline case (Schumaker 2007, Thm 6.27 with (2.119),
(2.121)). If `m` is `α` times continuously differentiable on the compact interval `[a, b]` (so
`m^{(α)}` is uniformly continuous there) and the spline order satisfies `s ≥ α`, then the best
uniform approximation error of the spline basis of order `s` with `N` uniformly spaced knots,
`K = N + s + 1` coefficients, satisfies `δ*_K = o(K^{−α})`, i.e. `K^α δ*_K → 0` as `N → ∞`. -/
theorem theorem_20_1_spline {a b : ℝ} (hab : a < b) {s α : ℕ} (hα : α ≤ s) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ α m (Set.Icc a b)) :
    Tendsto (fun N : ℕ => ((N + s + 1 : ℕ) : ℝ) ^ α *
      deltaStar (splineBasis s N (uniformKnots a b N)) m (Set.Icc a b)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsα : (0 : ℝ) < ((s : ℝ) + 1) ^ α := by positivity
  obtain ⟨N₀, hN₀⟩ := splapx_rate hab α s hα hm (ε := ε / (2 * ((s : ℝ) + 1) ^ α))
    (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨S, ⟨β, hβ⟩, hSb⟩ := hN₀ N hN
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hNα : 0 < ((N : ℝ) + 1) ^ α := by positivity
  have hδ : deltaStar (splineBasis s N (uniformKnots a b N)) m (Set.Icc a b) ≤
      ε / (2 * ((s : ℝ) + 1) ^ α) / ((N : ℝ) + 1) ^ α := by
    refine deltaStar_le (by positivity) β fun x hx => ?_
    rw [← hβ x hx, le_div_iff₀ hNα, mul_comm]
    exact hSb x hx
  have h0 := deltaStar_nonneg (splineBasis s N (uniformKnots a b N)) m (Set.Icc a b)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hK : ((N + s + 1 : ℕ) : ℝ) ≤ ((s : ℝ) + 1) * ((N : ℝ) + 1) := by
    push_cast
    nlinarith [(N.cast_nonneg : (0 : ℝ) ≤ N), (s.cast_nonneg : (0 : ℝ) ≤ s)]
  have hKα : ((N + s + 1 : ℕ) : ℝ) ^ α ≤ ((s : ℝ) + 1) ^ α * ((N : ℝ) + 1) ^ α := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hK α
  calc ((N + s + 1 : ℕ) : ℝ) ^ α * deltaStar (splineBasis s N (uniformKnots a b N)) m
        (Set.Icc a b)
      ≤ ((s : ℝ) + 1) ^ α * ((N : ℝ) + 1) ^ α *
          (ε / (2 * ((s : ℝ) + 1) ^ α) / ((N : ℝ) + 1) ^ α) :=
        mul_le_mul hKα hδ h0 (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- **Theorem 20.1** (Hansen, p. 716), linear spline case (Schumaker 2007, Thm 6.15, (6.28)).
If `m` is twice continuously differentiable on the compact interval `[a, b]`, then the best
uniform approximation error of the linear spline basis (`s = 1`) with `N` uniformly spaced
knots, `K = N + 2` coefficients, satisfies `δ*_K = O(K^{−2})`: `K² δ*_K ≤ C` for all `N`. -/
theorem theorem_20_1_linear_spline {a b : ℝ} (hab : a < b) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 2 m (Set.Icc a b)) :
    ∃ C : ℝ, ∀ N : ℕ, ((N + 2 : ℕ) : ℝ) ^ 2 *
      deltaStar (splineBasis 1 N (uniformKnots a b N)) m (Set.Icc a b) ≤ C := by
  have hsu := uniqueDiffOn_Icc hab
  have hm' : ContDiffOn ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) m (Set.Icc a b) := by exact_mod_cast hm
  obtain ⟨hdiff, -, hd⟩ := (contDiffOn_succ_iff_derivWithin hsu).mp hm'
  have hd' : ContDiffOn ℝ (((0 : ℕ) : WithTop ℕ∞) + 1) (derivWithin m (Set.Icc a b))
      (Set.Icc a b) := by exact_mod_cast hd
  obtain ⟨hdiff2, -, hd2⟩ := (contDiffOn_succ_iff_derivWithin hsu).mp hd'
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hd2.continuousOn
  set M := max M₀ 0 with hMdef
  have hM : 0 ≤ M := le_max_right _ _
  have hMb : ∀ x ∈ Set.Icc a b,
      |derivWithin (derivWithin m (Set.Icc a b)) (Set.Icc a b) x| ≤ M := by
    intro x hx
    have := hM₀ x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  have hba : 0 < b - a := by linarith
  set C₀ := splapxConst 0
  set C₁ := splapxConst 1
  have hC₀ : 0 ≤ C₀ := zero_le_one.trans (splapx_one_le_const 0)
  have hC₁ : 0 ≤ C₁ := zero_le_one.trans (splapx_one_le_const 1)
  refine ⟨C₁ * (C₀ * M) * (2 * (b - a)) ^ 2, fun N => ?_⟩
  set h := (b - a) / ((N : ℝ) + 1) with hhdef
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hh : 0 < h := div_pos hba hN1
  have hω : jacksonOmega (derivWithin m (Set.Icc a b)) a b h ≤ h * M :=
    jackson_omega_le_mul_derivWithin hM hh.le hdiff2 hMb
  obtain ⟨q, hq, hqb⟩ := splapx_zeroth hab 0 N hd.continuousOn
  have he : ∀ x ∈ Set.Icc a b, |derivWithin m (Set.Icc a b) x - q x| ≤ C₀ * (h * M) :=
    fun x hx => (hqb x hx).trans (mul_le_mul_of_nonneg_left hω hC₀)
  obtain ⟨S, ⟨β, hβ⟩, hSb⟩ := splapx_deriv_step hab 0 N
    (fun x hx => (hdiff x hx).hasDerivWithinAt) hq he
  have hδ : deltaStar (splineBasis 1 N (uniformKnots a b N)) m (Set.Icc a b) ≤
      C₁ * (C₀ * M) * (h * h) := by
    refine deltaStar_le (by positivity) β fun x hx => ?_
    rw [← hβ x hx]
    refine (hSb x hx).trans (le_of_eq ?_)
    ring
  have h0 := deltaStar_nonneg (splineBasis 1 N (uniformKnots a b N)) m (Set.Icc a b)
  have hK : ((N + 2 : ℕ) : ℝ) * h ≤ 2 * (b - a) := by
    rw [hhdef, mul_div_assoc', div_le_iff₀ hN1]
    push_cast
    nlinarith
  have hK0 : (0 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) * h := by positivity
  calc ((N + 2 : ℕ) : ℝ) ^ 2 * deltaStar (splineBasis 1 N (uniformKnots a b N)) m (Set.Icc a b)
      ≤ ((N + 2 : ℕ) : ℝ) ^ 2 * (C₁ * (C₀ * M) * (h * h)) :=
        mul_le_mul_of_nonneg_left hδ (by positivity)
    _ = C₁ * (C₀ * M) * (((N + 2 : ℕ) : ℝ) * h) ^ 2 := by ring
    _ ≤ C₁ * (C₀ * M) * (2 * (b - a)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK0 hK 2) (by positivity)

end Hansen.SeriesRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Splines (§20.5)

Hansen, *Econometrics* (2022), §20.5, pp. 711–712.

* Linear spline with one knot `m_K(x) = β₀ + β₁x + β₂(x − τ)1{x ≥ τ}`: linear with slope `β₁`
  left of `τ` and slope `β₁ + β₂` right of `τ`, and continuous at `τ` (`spline_linear_left`,
  `spline_linear_right`, `spline_linear_continuous`, `spline_linear_slope_left`,
  `spline_linear_slope_right`).
* The printed linear spline with two knots, `β₀ + β₁x + β₂(x − τ₁)1{x ≥ τ₂} + β₃(x − τ₂)1{x ≥ τ₂}`,
  is not a linear spline: it jumps at `τ₂` (`spline_two_knot_printed_false`); the intended
  `β₂(x − τ₁)1{x ≥ τ₁}` gives a continuous function (`spline_two_knot_continuous`).
* Quadratic spline with one knot `β₀ + β₁x + β₂x² + β₃(x − τ)²1{x ≥ τ}`: first derivative
  `β₁ + 2β₂x + 2β₃(x − τ)1{x ≥ τ}`, continuous, equal to `β₁ + 2β₂τ` at `τ`; second derivative
  `2β₂` left of `τ` and `2(β₂ + β₃)` right of `τ` (`spline_quadratic_hasDerivAt`,
  `spline_quadratic_deriv_at_knot`, `spline_quadratic_second_left`,
  `spline_quadratic_second_right`).
* A spline of order `p ≥ 1` with `N` knots has `K = N + p + 1` coefficients and is `C^{p−1}`
  (`spline_card`, `spline_contDiff`), from `splapx_truncPow_contDiff`.
-/

open Matrix Filter Topology

namespace Hansen.SeriesRegression

/-- Hansen, §20.5, p. 711: the linear spline with one knot
`m_K(x) = β₀ + β₁x + β₂(x − τ)1{x ≥ τ}`. -/
noncomputable def linSpline1 (β₀ β₁ β₂ τ x : ℝ) : ℝ :=
  β₀ + β₁ * x + β₂ * truncPow 1 τ x

/-- Hansen, §20.5, p. 711: for `x ≤ τ`, `m_K(x) = β₀ + β₁x`. -/
theorem spline_linear_left (β₀ β₁ β₂ : ℝ) {τ x : ℝ} (hx : x ≤ τ) :
    linSpline1 β₀ β₁ β₂ τ x = β₀ + β₁ * x := by
  rcases hx.lt_or_eq with h | h
  · simp [linSpline1, truncPow, not_le.mpr h]
  · subst h; simp [linSpline1, truncPow]

/-- Hansen, §20.5, p. 711: for `x ≥ τ`, `m_K(x) = (β₀ − β₂τ) + (β₁ + β₂)x`, linear with slope
`β₁ + β₂`. -/
theorem spline_linear_right (β₀ β₁ β₂ : ℝ) {τ x : ℝ} (hx : τ ≤ x) :
    linSpline1 β₀ β₁ β₂ τ x = (β₀ - β₂ * τ) + (β₁ + β₂) * x := by
  simp only [linSpline1, truncPow, hx, ↓reduceIte, pow_one]
  ring

/-- Hansen, §20.5, p. 711: the linear spline is continuous (in particular at `x = τ`). -/
theorem spline_linear_continuous (β₀ β₁ β₂ τ : ℝ) : Continuous (linSpline1 β₀ β₁ β₂ τ) := by
  have := splapx_truncPow_continuous 0 τ
  unfold linSpline1
  fun_prop

/-- Hansen, §20.5, p. 711: left of the knot the slope is `β₁`. -/
theorem spline_linear_slope_left (β₀ β₁ β₂ : ℝ) {τ x : ℝ} (hx : x < τ) :
    HasDerivAt (linSpline1 β₀ β₁ β₂ τ) β₁ x := by
  have hev : (fun y => β₀ + β₁ * y) =ᶠ[𝓝 x] linSpline1 β₀ β₁ β₂ τ := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact (spline_linear_left β₀ β₁ β₂ (le_of_lt hy)).symm
  have h : HasDerivAt (fun y => β₀ + β₁ * y) β₁ x := by
    simpa using ((hasDerivAt_id x).const_mul β₁).const_add β₀
  exact h.congr_of_eventuallyEq hev.symm

/-- Hansen, §20.5, p. 711: right of the knot the slope is `β₁ + β₂`; `β₂` is the change in
slope at `τ`. -/
theorem spline_linear_slope_right (β₀ β₁ β₂ : ℝ) {τ x : ℝ} (hx : τ < x) :
    HasDerivAt (linSpline1 β₀ β₁ β₂ τ) (β₁ + β₂) x := by
  have hev : (fun y => (β₀ - β₂ * τ) + (β₁ + β₂) * y) =ᶠ[𝓝 x] linSpline1 β₀ β₁ β₂ τ := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (spline_linear_right β₀ β₁ β₂ (le_of_lt hy)).symm
  have h : HasDerivAt (fun y => (β₀ - β₂ * τ) + (β₁ + β₂) * y) (β₁ + β₂) x := by
    simpa using ((hasDerivAt_id x).const_mul (β₁ + β₂)).const_add (β₀ - β₂ * τ)
  exact h.congr_of_eventuallyEq hev.symm

/-- Hansen, §20.5, p. 711, as printed: the "linear spline with two knots"
`β₀ + β₁x + β₂(x − τ₁)1{x ≥ τ₂} + β₃(x − τ₂)1{x ≥ τ₂}`. -/
noncomputable def linSpline2Printed (β₀ β₁ β₂ β₃ τ₁ τ₂ x : ℝ) : ℝ :=
  β₀ + β₁ * x + β₂ * (if τ₂ ≤ x then x - τ₁ else 0) + β₃ * (if τ₂ ≤ x then x - τ₂ else 0)

/-- Hansen, §20.5, p. 711 (misprint): the printed two-knot function is not continuous, so it is
not a linear spline: with `β = (0, 0, 1, 0)`, `τ₁ = 0`, `τ₂ = 1` it jumps from `0` to `1` at
`x = 1`. -/
theorem spline_two_knot_printed_false :
    ¬ Continuous (linSpline2Printed 0 0 1 0 0 1) := by
  intro hc
  have hlim : Tendsto (linSpline2Printed 0 0 1 0 0 1) (𝓝[<] 1)
      (𝓝 (linSpline2Printed 0 0 1 0 0 1 1)) := hc.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
  have hval : linSpline2Printed 0 0 1 0 0 1 1 = 1 := by norm_num [linSpline2Printed]
  have hev : linSpline2Printed 0 0 1 0 0 1 =ᶠ[𝓝[<] 1] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have : ¬ (1 : ℝ) ≤ y := not_le.mpr hy
    simp [linSpline2Printed, this]
  rw [hval] at hlim
  have h0 := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  norm_num at h0

/-- Hansen, §20.5, p. 711 (corrected): the linear spline with two knots
`β₀ + β₁x + β₂(x − τ₁)1{x ≥ τ₁} + β₃(x − τ₂)1{x ≥ τ₂}` is continuous. -/
theorem spline_two_knot_continuous (β₀ β₁ β₂ β₃ τ₁ τ₂ : ℝ) :
    Continuous fun x => β₀ + β₁ * x + β₂ * truncPow 1 τ₁ x + β₃ * truncPow 1 τ₂ x := by
  have h1 := splapx_truncPow_continuous 0 τ₁
  have h2 := splapx_truncPow_continuous 0 τ₂
  fun_prop

/-- Hansen, §20.5, p. 711: the quadratic spline with one knot
`m_K(x) = β₀ + β₁x + β₂x² + β₃(x − τ)²1{x ≥ τ}`. -/
noncomputable def quadSpline1 (β₀ β₁ β₂ β₃ τ x : ℝ) : ℝ :=
  β₀ + β₁ * x + β₂ * x ^ 2 + β₃ * truncPow 2 τ x

/-- Hansen, §20.5, pp. 711–712: the quadratic spline is differentiable with derivative
`β₁ + 2β₂x + 2β₃(x − τ)1{x ≥ τ}`, a continuous function. -/
theorem spline_quadratic_hasDerivAt (β₀ β₁ β₂ β₃ τ x : ℝ) :
    HasDerivAt (quadSpline1 β₀ β₁ β₂ β₃ τ)
      (β₁ + 2 * β₂ * x + 2 * β₃ * truncPow 1 τ x) x := by
  have h := splapx_truncPow_hasDerivAt 0 τ x
  have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have := ((((hasDerivAt_id x).const_mul β₁).const_add β₀).add (hp.const_mul β₂)).add
    (h.const_mul β₃)
  convert this using 1
  · ext y; simp [quadSpline1]
  · simp; ring

/-- Hansen, §20.5, p. 712: the first derivative at the knot is `m_K′(τ) = β₁ + 2β₂τ`, and the
derivative is continuous. -/
theorem spline_quadratic_deriv_at_knot (β₀ β₁ β₂ β₃ τ : ℝ) :
    deriv (quadSpline1 β₀ β₁ β₂ β₃ τ) τ = β₁ + 2 * β₂ * τ ∧
      Continuous (deriv (quadSpline1 β₀ β₁ β₂ β₃ τ)) := by
  have hd : deriv (quadSpline1 β₀ β₁ β₂ β₃ τ) =
      fun x => β₁ + 2 * β₂ * x + 2 * β₃ * truncPow 1 τ x :=
    funext fun x => (spline_quadratic_hasDerivAt β₀ β₁ β₂ β₃ τ x).deriv
  refine ⟨by simp [hd, truncPow], ?_⟩
  rw [hd]
  have := splapx_truncPow_continuous 0 τ
  fun_prop

/-- Hansen, §20.5, p. 711: for `x < τ` the second derivative is `2β₂`. -/
theorem spline_quadratic_second_left (β₀ β₁ β₂ β₃ : ℝ) {τ x : ℝ} (hx : x < τ) :
    HasDerivAt (deriv (quadSpline1 β₀ β₁ β₂ β₃ τ)) (2 * β₂) x := by
  have hd : deriv (quadSpline1 β₀ β₁ β₂ β₃ τ) =
      fun x => β₁ + 2 * β₂ * x + 2 * β₃ * truncPow 1 τ x :=
    funext fun x => (spline_quadratic_hasDerivAt β₀ β₁ β₂ β₃ τ x).deriv
  rw [hd]
  have hev : (fun y => β₁ + 2 * β₂ * y) =ᶠ[𝓝 x]
      fun y => β₁ + 2 * β₂ * y + 2 * β₃ * truncPow 1 τ y := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp [truncPow, not_le.mpr (Set.mem_Iio.mp hy)]
  have h : HasDerivAt (fun y => β₁ + 2 * β₂ * y) (2 * β₂) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 * β₂)).const_add β₁
  exact h.congr_of_eventuallyEq hev.symm

/-- Hansen, §20.5, p. 711: for `x > τ` the second derivative is `2(β₂ + β₃)`, so `2β₃` is the
change in the second derivative at `τ`. -/
theorem spline_quadratic_second_right (β₀ β₁ β₂ β₃ : ℝ) {τ x : ℝ} (hx : τ < x) :
    HasDerivAt (deriv (quadSpline1 β₀ β₁ β₂ β₃ τ)) (2 * (β₂ + β₃)) x := by
  have hd : deriv (quadSpline1 β₀ β₁ β₂ β₃ τ) =
      fun x => β₁ + 2 * β₂ * x + 2 * β₃ * truncPow 1 τ x :=
    funext fun x => (spline_quadratic_hasDerivAt β₀ β₁ β₂ β₃ τ x).deriv
  rw [hd]
  have hev : (fun y => (β₁ - 2 * β₃ * τ) + 2 * (β₂ + β₃) * y) =ᶠ[𝓝 x]
      fun y => β₁ + 2 * β₂ * y + 2 * β₃ * truncPow 1 τ y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp only [truncPow, le_of_lt (Set.mem_Ioi.mp hy), ↓reduceIte, pow_one]
    ring
  have h : HasDerivAt (fun y => (β₁ - 2 * β₃ * τ) + 2 * (β₂ + β₃) * y) (2 * (β₂ + β₃)) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 * (β₂ + β₃))).const_add (β₁ - 2 * β₃ * τ)
  exact h.congr_of_eventuallyEq hev.symm

/-- Hansen, §20.5, p. 712: a `p`-th order spline with `N` knots has `K = N + p + 1`
coefficients. -/
theorem spline_card (p N : ℕ) : Fintype.card (Fin (p + 1 + N)) = N + p + 1 := by
  simp only [Fintype.card_fin]; ring

/-- Hansen, §20.5, p. 711: a spline of order `p + 1` (any knots, any coefficients) has
continuous derivatives up to order `p` (a linear spline is continuous, a quadratic spline has
a continuous first derivative, a cubic spline continuous first and second derivatives). -/
theorem spline_contDiff (p N : ℕ) (τ : Fin N → ℝ) (β : Fin (p + 1 + 1 + N) → ℝ) :
    ContDiff ℝ p fun x => splineBasis (p + 1) N τ x ⬝ᵥ β := by
  have e : (fun x => splineBasis (p + 1) N τ x ⬝ᵥ β) = fun x =>
      ∑ j : Fin (p + 1 + 1), x ^ (j : ℕ) * β (Fin.castAdd N j) +
        ∑ k : Fin N, truncPow (p + 1) (τ k) x * β (Fin.natAdd (p + 1 + 1) k) :=
    funext fun x => splapx_splineBasis_dot (p + 1) N τ x β
  rw [e]
  refine ContDiff.add (ContDiff.sum fun j _ => ?_) (ContDiff.sum fun k _ => ?_)
  · exact (contDiff_id.pow _).mul contDiff_const
  · exact (splapx_truncPow_contDiff p (τ k)).mul contDiff_const

end Hansen.SeriesRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Orthogonal polynomials (§20.4)

Hansen, *Econometrics* (2022), §20.4, pp. 710–711.

**Legendre** (`orth_legendre`, the book's formula `2^{−j} Σ_ℓ C(j, ℓ)²(x − 1)^{j−ℓ}(x + 1)^ℓ`):
it equals Miao's Rodrigues polynomial `Miao.NumericalMethods.ni_legendre` (Leibniz's rule,
`orth_legendre_eq_ni`); the first four (`orth_legendre_zero` … `_three`); the recurrence
`(j + 1)p_{j+1} = (2j + 1)x pⱼ − j p_{j−1}` (`orth_legendre_bonnet`, `orth_legendre_recurrence`,
from `p′_{n+1} = X p′ₙ + (n + 1)pₙ` and `p′_{n+2} = (2n + 3)p_{n+1} + p′ₙ`); `pⱼ(1) = 1`,
`pⱼ(−1) = (−1)ʲ`; orthogonality on `[−1, 1]` (uniform density; from Miao's
`ni_legendre_orthogonal_low`) and `∫_{−1}^{1} pⱼ² = 2/(2j + 1)` (`orth_legendre_sq_integral`);
Legendre's equation and `|pⱼ(x)| ≤ 1` on `[−1, 1]` (`orth_legendre_abs_le_one`, via the monotone
function `pⱼ² + (1 − x²)p′ⱼ²/(j(j + 1))`); the reparametrisation `X*_K = A_K X_K` with `A_K` lower
triangular with positive diagonal (`orth_legendreMatrix_mulVec`, `orth_legendreMatrix_det_pos`),
so `span{p₀, …, p_{K−1}} = span{1, …, x^{K−1}}`.

**Laguerre** (`orth_laguerre`, the book's `Σ_ℓ C(j, ℓ)(−x)^ℓ/ℓ!`): equal to Miao's Rodrigues
polynomial `ni_laguerre` (binomial expansion of `(D − 1)ⁿ`, `orth_laguerre_eq_ni`); the first
four; the recurrence `(j + 1)p_{j+1} = (2j + 1 − x)pⱼ − j p_{j−1}`; orthogonality on `[0, ∞)`
with weight `e^{−x}` (Miao's `ni_laguerre_orthogonal`).

**Hermite** (probabilists', `orth_hermite` = Mathlib's `Polynomial.hermite`): the first four; the
recurrence `p_{j+1} = x pⱼ − j p_{j−1}`; orthogonality under the standard normal
(`orth_hermite_orthogonal`, from Miao's physicists' `ni_hermite_orthogonal_low` via
`Hₙ(y) = 2^{n/2} Heₙ(√2 y)`); the explicit formula from Mathlib's `coeff_hermite_explicit`.

Departure (printed error, p. 711): the explicit Hermite formula is printed with `x^{ℓ−2j}`; the
exponent must be `j − 2ℓ` (`orth_hermite_formula`); as printed it fails at `j = 2`, `x = 2`
(`orth_hermite_formula_printed_false`: `−1/16 ≠ 3`). Orthogonality is stated as
`∫ pᵢpⱼ w = 0` with the book's weight `w` (for Legendre `w = 1` on `[−1, 1]`, i.e. the uniform
density up to the factor `1/2`). Sample orthogonalisation (R's `poly`) is not formalised.
-/

open Matrix Polynomial

namespace Hansen.SeriesRegression

open Miao.NumericalMethods

/-- Hansen, §20.4, p. 710: the Legendre polynomial
`p_j(x) = 2^{−j} Σ_{ℓ=0}^{j} C(j, ℓ)² (x − 1)^{j−ℓ} (x + 1)^ℓ`. -/
noncomputable def orth_legendre (j : ℕ) : ℝ[X] :=
  C ((2 : ℝ)⁻¹ ^ j) * ∑ l ∈ Finset.range (j + 1),
    C ((j.choose l : ℝ) ^ 2) * (X - 1) ^ (j - l) * (X + 1) ^ l

/-- Hansen, §20.4, p. 710: the book's formula is Rodrigues' Legendre polynomial
`((−1)ʲ/(2ʲ j!)) Dʲ(1 − X²)ʲ` of Miao (`Miao.NumericalMethods.ni_legendre`), by Leibniz's rule
applied to `(1 − X²)ʲ = (−1)ʲ (X + 1)ʲ (X − 1)ʲ`. -/
theorem orth_legendre_eq_ni (n : ℕ) : orth_legendre n = ni_legendre n := by
  have hfac : ((n.factorial : ℝ)) ≠ 0 := by positivity
  have h1 : (1 - X ^ 2 : ℝ[X]) = C (-1) * ((X + C 1) * (X - C 1)) := by
    simp only [map_neg, map_one]; ring
  have hL := iterate_derivative_mul (n := n) ((X + C (1 : ℝ)) ^ n) ((X - C 1) ^ n)
  simp only [ni_legendre, ni_legendreGen]
  rw [h1, mul_pow, mul_pow (X + C 1), ← C_pow, iterate_derivative_C_mul, hL, orth_legendre,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [iterate_derivative_X_add_pow, iterate_derivative_X_sub_pow, Nat.sub_sub_self hk']
  have key : ((n.choose k : ℝ) * (n.descFactorial (n - k) : ℝ) * (n.descFactorial k : ℝ)) =
      n.factorial * (n.choose k : ℝ) ^ 2 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.choose_symm hk']
    rw [← Nat.choose_mul_factorial_mul_factorial hk']
    push_cast
    ring
  simp only [nsmul_eq_mul, map_one]
  rw [← C_eq_natCast, ← C_eq_natCast, ← C_eq_natCast]
  have e : C ((-1 : ℝ) ^ n / (2 ^ n * n.factorial)) * (C ((-1) ^ n) *
      (C (n.choose k : ℝ) * (C (n.descFactorial (n - k) : ℝ) * (X + 1) ^ k *
        (C (n.descFactorial k : ℝ) * (X - 1) ^ (n - k))))) =
      C ((-1 : ℝ) ^ n / (2 ^ n * n.factorial) * (-1) ^ n *
        ((n.choose k : ℝ) * (n.descFactorial (n - k) : ℝ) * (n.descFactorial k : ℝ))) *
        ((X - 1) ^ (n - k) * (X + 1) ^ k) := by
    simp only [map_mul]; ring
  rw [e, key]
  have e2 : C ((2 : ℝ)⁻¹ ^ n) * (C ((n.choose k : ℝ) ^ 2) * (X - 1) ^ (n - k) * (X + 1) ^ k) =
      C ((2 : ℝ)⁻¹ ^ n * (n.choose k : ℝ) ^ 2) * ((X - 1) ^ (n - k) * (X + 1) ^ k) := by
    simp only [map_mul]; ring
  rw [e2]
  congr 2
  field_simp
  have h2 : ((1 : ℝ) / 2) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
  have h3 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc ((1 : ℝ) / 2) ^ n * (n.choose k : ℝ) ^ 2 * 2 ^ n
      = (((1 : ℝ) / 2) ^ n * 2 ^ n) * (n.choose k : ℝ) ^ 2 := by ring
    _ = (n.choose k : ℝ) ^ 2 * ((-1 : ℝ) ^ n) ^ 2 := by rw [h2, h3]; ring
    _ = _ := by ring

/-- Hansen, §20.4, p. 710: `p_j(1) = 1`. -/
theorem orth_legendre_eval_one (j : ℕ) : (orth_legendre j).eval 1 = 1 := by
  simp only [orth_legendre, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_sub, eval_add,
    eval_X, eval_one]
  rw [Finset.sum_eq_single j]
  · simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_pow, one_mul]
    rw [← mul_pow]; norm_num
  · intro l hl hlj
    have : 0 < j - l := by have := Finset.mem_range.mp hl; omega
    simp [zero_pow this.ne']
  · intro h; simp at h

/-- Hansen, §20.4, p. 710: `p_j(−1) = (−1)ʲ`. -/
theorem orth_legendre_eval_neg_one (j : ℕ) : (orth_legendre j).eval (-1) = (-1) ^ j := by
  simp only [orth_legendre, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_sub, eval_add,
    eval_X, eval_one]
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.choose_zero_right, Nat.sub_zero, pow_zero, Nat.cast_one, one_pow, one_mul,
      mul_one]
    rw [← mul_pow]; norm_num
  · intro l _ hl0
    simp [zero_pow hl0]
  · intro h; simp at h

/-- Hansen, §20.4, p. 710 (proof step): `D^{m+2}((1 − X²)g) = (1 − X²)D^{m+2}g
− 2(m + 2)X D^{m+1}g − (m + 2)(m + 1)D^m g` (Leibniz's rule with a quadratic factor). -/
theorem orth_iterate_derivative_gen_mul (m : ℕ) (g : ℝ[X]) :
    derivative^[m + 2] ((1 - X ^ 2) * g) = (1 - X ^ 2) * derivative^[m + 2] g
      - 2 * ((m : ℝ[X]) + 2) * X * derivative^[m + 1] g
      - ((m : ℝ[X]) + 2) * ((m : ℝ[X]) + 1) * derivative^[m] g := by
  induction m with
  | zero =>
    simp [Function.iterate_succ_apply', derivative_mul]
    ring
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 from rfl, Function.iterate_succ_apply', ih]
    simp only [Function.iterate_succ_apply', derivative_mul, derivative_sub, derivative_one,
      derivative_X_pow, derivative_X, derivative_add, derivative_natCast, derivative_ofNat,
      Nat.cast_add, Nat.cast_one]
    simp only [map_ofNat, Nat.cast_ofNat]
    ring

/-- Hansen, §20.4, p. 710 (proof step): `D(1 − X²)^{n+1} = −2(n + 1)(1 − X²)ⁿ X`. -/
theorem orth_derivative_gen_succ (n : ℕ) :
    derivative ((1 - X ^ 2 : ℝ[X]) ^ (n + 1)) =
      C (-2 * ((n : ℝ) + 1)) * ((1 - X ^ 2) ^ n * X) := by
  rw [derivative_pow_succ]
  simp only [derivative_sub, derivative_one, derivative_X_pow, map_mul, map_neg, map_add,
    map_natCast, map_one, map_ofNat, Nat.cast_ofNat]
  ring

/-- Hansen, §20.4, p. 710 (proof step): `D²(1 − X²)^{n+2} = 4(n + 2)(n + 1)(1 − X²)ⁿ
− 2(n + 2)(2n + 3)(1 − X²)^{n+1}`. -/
theorem orth_derivative_two_gen (n : ℕ) :
    derivative (derivative ((1 - X ^ 2 : ℝ[X]) ^ (n + 2))) =
      C (4 * ((n : ℝ) + 2) * ((n : ℝ) + 1)) * (1 - X ^ 2) ^ n
        - C (2 * ((n : ℝ) + 2) * (2 * n + 3)) * (1 - X ^ 2) ^ (n + 1) := by
  rw [show n + 2 = (n + 1) + 1 from rfl, orth_derivative_gen_succ, derivative_C_mul,
    derivative_mul, orth_derivative_gen_succ]
  simp only [derivative_X, pow_succ, map_mul, map_neg, map_add, map_natCast, map_one, map_ofNat]
  push_cast
  ring

/-- Hansen, §20.4, p. 710 (proof step): with `Rₙ = Dⁿ(1 − X²)ⁿ`,
`D R_{n+1} = −2(n + 1)(X D Rₙ + (n + 1)Rₙ)`. -/
theorem orth_gen_deriv_A (n : ℕ) :
    derivative (derivative (derivative^[n] ((1 - X ^ 2 : ℝ[X]) ^ (n + 1)))) =
      C (-2 * ((n : ℝ) + 1)) * (derivative (derivative^[n] ((1 - X ^ 2) ^ n)) * X
        + ((n : ℝ[X]) + 1) * derivative^[n] ((1 - X ^ 2) ^ n)) := by
  have h := congrArg (derivative^[n + 1]) (orth_derivative_gen_succ n)
  simp only [iterate_derivative_C_mul, iterate_derivative_mul_X, Nat.add_sub_cancel,
    nsmul_eq_mul] at h
  simp only [← Function.iterate_succ_apply, Function.iterate_succ_apply'] at h ⊢
  push_cast at h ⊢
  linear_combination h

/-- Hansen, §20.4, p. 710 (proof step): `D R_{n+2} = (n + 2)(4(n + 1) D Rₙ
− 2(2n + 3) R_{n+1})` with `Rₙ = Dⁿ(1 − X²)ⁿ`. -/
theorem orth_gen_deriv_B (n : ℕ) :
    derivative (derivative^[n + 2] ((1 - X ^ 2 : ℝ[X]) ^ (n + 2))) =
      C (4 * ((n : ℝ) + 2) * ((n : ℝ) + 1)) * derivative^[n + 1] ((1 - X ^ 2) ^ n)
        - C (2 * ((n : ℝ) + 2) * (2 * n + 3)) * derivative^[n + 1] ((1 - X ^ 2) ^ (n + 1)) := by
  have h := congrArg (derivative^[n + 1]) (orth_derivative_two_gen n)
  simp only [iterate_derivative_sub, iterate_derivative_C_mul] at h
  rw [← h, ← Function.iterate_succ_apply' derivative, ← Function.iterate_succ_apply,
    ← Function.iterate_succ_apply]

/-- Hansen, §20.4, p. 710 (proof step): the Legendre differential equation for
`R_{n+1} = D^{n+1}(1 − X²)^{n+1}`: `(1 − X²)R″ − 2X R′ + (n + 1)(n + 2)R = 0`. -/
theorem orth_gen_ode (n : ℕ) :
    (1 - X ^ 2) * derivative (derivative (derivative^[n + 1] ((1 - X ^ 2 : ℝ[X]) ^ (n + 1))))
      - 2 * X * derivative (derivative^[n + 1] ((1 - X ^ 2) ^ (n + 1)))
      + ((n : ℝ[X]) + 1) * ((n : ℝ[X]) + 2) * derivative^[n + 1] ((1 - X ^ 2) ^ (n + 1))
      = 0 := by
  have h1 : (1 - X ^ 2 : ℝ[X]) * derivative ((1 - X ^ 2) ^ (n + 1)) =
      C (-2 * ((n : ℝ) + 1)) * ((1 - X ^ 2) ^ (n + 1) * X) := by
    rw [orth_derivative_gen_succ, pow_succ]; ring
  have h2 := congrArg (derivative^[n + 2]) h1
  rw [orth_iterate_derivative_gen_mul, iterate_derivative_C_mul, iterate_derivative_mul_X]
    at h2
  simp only [← Function.iterate_succ_apply, nsmul_eq_mul, show n + 2 - 1 = n + 1 from rfl]
    at h2
  simp only [Function.iterate_succ_apply'] at h2 ⊢
  push_cast at h2 ⊢
  simp only [map_mul, map_neg, map_add, map_natCast, map_one, map_ofNat] at h2
  linear_combination h2

/-- Hansen, §20.4, p. 710 (proof step): `p′_{n+1} = X p′ₙ + (n + 1)pₙ`. -/
theorem orth_legendre_deriv_succ (n : ℕ) :
    derivative (orth_legendre (n + 1)) =
      X * derivative (orth_legendre n) + ((n : ℝ[X]) + 1) * orth_legendre n := by
  simp only [orth_legendre_eq_ni, ni_legendre, ni_legendreGen, derivative_C_mul]
  have h := orth_gen_deriv_A n
  simp only [Function.iterate_succ_apply'] at h ⊢
  rw [h]
  have hc : (-1 : ℝ) ^ (n + 1) / (2 ^ (n + 1) * ((n + 1).factorial : ℝ)) * (-2 * ((n : ℝ) + 1))
      = (-1) ^ n / (2 ^ n * (n.factorial : ℝ)) := by
    rw [Nat.factorial_succ]; push_cast; field_simp; ring
  have hC := congrArg C hc
  rw [map_mul] at hC
  linear_combination (derivative ((⇑derivative)^[n] ((1 - X ^ 2 : ℝ[X]) ^ n)) * X
    + ((n : ℝ[X]) + 1) * (⇑derivative)^[n] ((1 - X ^ 2 : ℝ[X]) ^ n)) * hC

/-- Hansen, §20.4, p. 710 (proof step): `p′_{n+2} = (2n + 3)p_{n+1} + p′ₙ`. -/
theorem orth_legendre_deriv_succ_succ (n : ℕ) :
    derivative (orth_legendre (n + 2)) =
      (2 * (n : ℝ[X]) + 3) * orth_legendre (n + 1) + derivative (orth_legendre n) := by
  simp only [orth_legendre_eq_ni, ni_legendre, ni_legendreGen, derivative_C_mul]
  rw [orth_gen_deriv_B n]
  simp only [Function.iterate_succ_apply']
  have hc1 : (-1 : ℝ) ^ (n + 2) / (2 ^ (n + 2) * ((n + 2).factorial : ℝ)) *
      (4 * ((n : ℝ) + 2) * ((n : ℝ) + 1)) = (-1) ^ n / (2 ^ n * (n.factorial : ℝ)) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; field_simp; ring
  have hc2 : (-1 : ℝ) ^ (n + 2) / (2 ^ (n + 2) * ((n + 2).factorial : ℝ)) *
      (2 * ((n : ℝ) + 2) * (2 * n + 3)) =
        -((2 * (n : ℝ) + 3) * ((-1) ^ (n + 1) / (2 ^ (n + 1) * ((n + 1).factorial : ℝ)))) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; field_simp; ring
  have hC1 := congrArg C hc1
  rw [map_mul] at hC1
  have hC2 : C ((-1 : ℝ) ^ (n + 2) / (2 ^ (n + 2) * ((n + 2).factorial : ℝ))) *
      C (2 * ((n : ℝ) + 2) * (2 * n + 3)) = -((2 * (n : ℝ[X]) + 3) *
        C ((-1) ^ (n + 1) / (2 ^ (n + 1) * ((n + 1).factorial : ℝ)))) := by
    rw [← map_mul, hc2, map_neg, map_mul]
    simp only [map_add, map_mul, map_natCast, map_ofNat]
  linear_combination (derivative ((⇑derivative)^[n] ((1 - X ^ 2 : ℝ[X]) ^ n))) * hC1
    - (derivative ((⇑derivative)^[n] ((1 - X ^ 2 : ℝ[X]) ^ (n + 1)))) * hC2

/-- Hansen, §20.4, p. 710: the recurrence `(n + 2)p_{n+2} = (2n + 3)X p_{n+1} − (n + 1)pₙ`
(the book's `(j + 1)p_{j+1} = (2j + 1)x pⱼ − j p_{j−1}` with `j = n + 1`; see
`orth_legendre_recurrence`). -/
theorem orth_legendre_bonnet (n : ℕ) :
    ((n : ℝ[X]) + 2) * orth_legendre (n + 2) =
      (2 * (n : ℝ[X]) + 3) * X * orth_legendre (n + 1) - ((n : ℝ[X]) + 1) * orth_legendre n := by
  set F : ℝ[X] := ((n : ℝ[X]) + 2) * orth_legendre (n + 2) -
    ((2 * (n : ℝ[X]) + 3) * X * orth_legendre (n + 1) - ((n : ℝ[X]) + 1) * orth_legendre n)
    with hF
  have hA := orth_legendre_deriv_succ (n + 1)
  have hB := orth_legendre_deriv_succ_succ n
  have hD : derivative F = 0 := by
    rw [hF]
    simp only [derivative_mul, derivative_sub, derivative_add, derivative_natCast,
      derivative_ofNat, derivative_X, derivative_one]
    push_cast at hA
    linear_combination (2 * (n : ℝ[X]) + 3) * hA - ((n : ℝ[X]) + 1) * hB
  have h1 : F.eval 1 = 0 := by
    rw [hF]
    simp only [eval_mul, eval_sub, eval_add, eval_natCast, eval_ofNat, eval_X, eval_one,
      orth_legendre_eval_one]
    ring
  have hC := eq_C_of_derivative_eq_zero hD
  have h0 : F = 0 := by
    rw [hC] at h1 ⊢
    rw [eval_C] at h1
    rw [h1, map_zero]
  exact sub_eq_zero.mp h0

/-- Hansen, §20.4, p. 710: the recurrence `(j + 1)p_{j+1}(x) = (2j + 1)x pⱼ(x) − j p_{j−1}(x)`
for `j ≥ 1`. -/
theorem orth_legendre_recurrence {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    ((j : ℝ) + 1) * (orth_legendre (j + 1)).eval x =
      (2 * (j : ℝ) + 1) * x * (orth_legendre j).eval x - j * (orth_legendre (j - 1)).eval x := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have h := congrArg (eval x) (orth_legendre_bonnet n)
  simp only [eval_mul, eval_sub, eval_add, eval_natCast, eval_ofNat, eval_X, eval_one] at h
  simp only [Nat.add_sub_cancel]
  push_cast
  linear_combination h

/-- Hansen, §20.4, p. 710: `p₀(x) = 1`. -/
theorem orth_legendre_zero : orth_legendre 0 = 1 := by
  simp [orth_legendre]

/-- Hansen, §20.4, p. 710: `p₁(x) = x`. -/
theorem orth_legendre_one : orth_legendre 1 = X := by
  refine Polynomial.funext fun x => ?_
  simp [orth_legendre, Finset.sum_range_succ]
  ring

/-- Hansen, §20.4, p. 710: `p₂(x) = (3x² − 1)/2`. -/
theorem orth_legendre_two (x : ℝ) : (orth_legendre 2).eval x = (3 * x ^ 2 - 1) / 2 := by
  simp [orth_legendre, Finset.sum_range_succ, Nat.choose]
  ring

/-- Hansen, §20.4, p. 710: `p₃(x) = (5x³ − 3x)/2`. -/
theorem orth_legendre_three (x : ℝ) : (orth_legendre 3).eval x = (5 * x ^ 3 - 3 * x) / 2 := by
  simp [orth_legendre, Finset.sum_range_succ, Nat.choose]
  ring

/-- Hansen, §20.4, p. 710 (proof step): Legendre's differential equation
`(1 − X²)p″ₙ − 2X p′ₙ + n(n + 1)pₙ = 0`. -/
theorem orth_legendre_ode (n : ℕ) :
    (1 - X ^ 2) * derivative (derivative (orth_legendre n)) - 2 * X * derivative (orth_legendre n)
      + (n : ℝ[X]) * ((n : ℝ[X]) + 1) * orth_legendre n = 0 := by
  rcases n with _ | n
  · simp [orth_legendre_zero]
  · rw [orth_legendre_eq_ni]
    simp only [ni_legendre, ni_legendreGen, derivative_C_mul]
    have h := orth_gen_ode n
    push_cast
    linear_combination C ((-1 : ℝ) ^ (n + 1) / (2 ^ (n + 1) * ((n + 1).factorial : ℝ))) * h

/-- Hansen, §20.4, p. 710 (proof step): for `n ≥ 1`, the polynomial
`Fₙ = pₙ² + (1 − X²)p′ₙ²/(n(n + 1))` has derivative `2X p′ₙ²/(n(n + 1))`. -/
theorem orth_legendre_energy_deriv (n : ℕ) :
    derivative (orth_legendre (n + 1) ^ 2 + C (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        (1 - X ^ 2) * derivative (orth_legendre (n + 1)) ^ 2) =
      2 * C (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * X * derivative (orth_legendre (n + 1)) ^ 2 := by
  have hode := orth_legendre_ode (n + 1)
  have hk : C (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * (((n : ℝ[X]) + 1) * ((n : ℝ[X]) + 2)) =
      1 := by
    have : (((n : ℝ[X]) + 1) * ((n : ℝ[X]) + 2)) = C (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      simp only [map_mul, map_add, map_natCast, map_one, map_ofNat]
    rw [this, ← map_mul, one_div, inv_mul_cancel₀ (by positivity), map_one]
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_C, derivative_sub,
    derivative_one, derivative_X]
  push_cast at hode ⊢
  simp only [map_ofNat, pow_one]
  linear_combination (2 * C (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
    derivative (orth_legendre (n + 1))) * hode
    - (2 * orth_legendre (n + 1) * derivative (orth_legendre (n + 1))) * hk

/-- Hansen, §20.4, p. 710: `|pⱼ(x)| ≤ 1` on `[−1, 1]` (the function
`pⱼ² + (1 − x²)p′ⱼ²/(j(j + 1))` decreases on `[−1, 0]`, increases on `[0, 1]`, and equals `1`
at `±1`). -/
theorem orth_legendre_abs_le_one (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(orth_legendre j).eval x| ≤ 1 := by
  rcases j with _ | n
  · simp [orth_legendre_zero]
  set P := orth_legendre (n + 1) with hP
  set c : ℝ := 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) with hc
  have hc0 : 0 ≤ c := by positivity
  set F : ℝ[X] := P ^ 2 + C c * (1 - X ^ 2) * derivative P ^ 2 with hF
  have hDF : derivative F = 2 * C c * X * derivative P ^ 2 := orth_legendre_energy_deriv n
  have hderiv : ∀ y, deriv (fun t => F.eval t) y = 2 * c * y * ((derivative P).eval y) ^ 2 := by
    intro y
    rw [Polynomial.deriv, hDF]
    simp
  have hF1 : F.eval 1 = 1 := by
    simp [hF, hP, orth_legendre_eval_one]
  have hFm1 : F.eval (-1) = 1 := by
    simp only [hF, hP, eval_add, eval_pow, eval_mul, eval_C, eval_sub, eval_one, eval_X,
      orth_legendre_eval_neg_one]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hle : P.eval x ^ 2 ≤ F.eval x := by
    have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have : 0 ≤ c * (1 - x ^ 2) * (derivative P).eval x ^ 2 := by positivity
    simp only [hF, eval_add, eval_pow, eval_mul, eval_C, eval_sub, eval_one, eval_X]
    linarith
  have hFx : F.eval x ≤ 1 := by
    rcases le_total 0 x with h0 | h0
    · have hmono : MonotoneOn (fun t => F.eval t) (Set.Icc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) F.continuous.continuousOn
          F.differentiable.differentiableOn fun y hy => ?_
        rw [interior_Icc] at hy
        rw [hderiv]
        have := hy.1.le
        positivity
      have := hmono ⟨h0, hx.2⟩ ⟨zero_le_one, le_rfl⟩ hx.2
      simpa [hF1] using this
    · have hanti : AntitoneOn (fun t => F.eval t) (Set.Icc (-1) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0) F.continuous.continuousOn
          F.differentiable.differentiableOn fun y hy => ?_
        rw [interior_Icc] at hy
        rw [hderiv]
        have h2 : 0 ≤ 2 * c * ((derivative P).eval y) ^ 2 := by positivity
        nlinarith [hy.2]
      have := hanti ⟨le_rfl, by norm_num⟩ ⟨hx.1, h0⟩ hx.1
      simpa [hFm1] using this
  rw [← sq_le_one_iff_abs_le_one]
  linarith

/-- Hansen, §20.4, p. 710: `pⱼ` is a polynomial of degree at most `j`. -/
theorem orth_legendre_natDegree_le (n : ℕ) : (orth_legendre n).natDegree ≤ n := by
  rw [orth_legendre_eq_ni]; exact ni_legendre_natDegree_le n

/-- Hansen, §20.4, p. 710: `∫_{−1}^{1} q pₙ = 0` for every polynomial `q` of degree `< n`
(Miao's `ni_legendre_orthogonal_low`). -/
theorem orth_legendre_integral_mul_low (q : ℝ[X]) {n : ℕ} (hq : q.natDegree < n) :
    ∫ x in (-1 : ℝ)..1, q.eval x * (orth_legendre n).eval x = 0 := by
  rw [orth_legendre_eq_ni]; exact ni_legendre_orthogonal_low n q hq

/-- Hansen, §20.4, p. 710: the Legendre polynomials are orthogonal on `[−1, 1]` with respect to
the uniform density, `∫_{−1}^{1} pᵢ pⱼ = 0` for `i ≠ j` (Miao's `ni_legendre_orthogonal`). -/
theorem orth_legendre_orthogonal {i j : ℕ} (hij : i ≠ j) :
    ∫ x in (-1 : ℝ)..1, (orth_legendre i).eval x * (orth_legendre j).eval x = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact orth_legendre_integral_mul_low _ ((orth_legendre_natDegree_le i).trans_lt h)
  · rw [← orth_legendre_integral_mul_low _ ((orth_legendre_natDegree_le j).trans_lt h)]
    exact intervalIntegral.integral_congr fun x _ => mul_comm _ _

/-- Hansen, §20.4, p. 710 (proof step): with `Nⱼ = ∫_{−1}^{1} pⱼ²`,
`(2n + 5)N_{n+2} = (2n + 3)N_{n+1}`. -/
theorem orth_legendre_norm_step (n : ℕ) :
    (2 * (n : ℝ) + 5) * ∫ x in (-1 : ℝ)..1, (orth_legendre (n + 2)).eval x ^ 2 =
      (2 * (n : ℝ) + 3) * ∫ x in (-1 : ℝ)..1, (orth_legendre (n + 1)).eval x ^ 2 := by
  set P0 := orth_legendre n
  set P1 := orth_legendre (n + 1)
  set P2 := orth_legendre (n + 2)
  set P3 := orth_legendre (n + 3)
  have hb0 : ∀ x : ℝ, ((n : ℝ) + 2) * P2.eval x =
      (2 * (n : ℝ) + 3) * x * P1.eval x - ((n : ℝ) + 1) * P0.eval x := by
    intro x
    have h := congrArg (eval x) (orth_legendre_bonnet n)
    simpa only [eval_mul, eval_sub, eval_add, eval_natCast, eval_ofNat, eval_X, eval_one] using h
  have hb1 : ∀ x : ℝ, ((n : ℝ) + 3) * P3.eval x =
      (2 * (n : ℝ) + 5) * x * P2.eval x - ((n : ℝ) + 2) * P1.eval x := by
    intro x
    have h := congrArg (eval x) (orth_legendre_bonnet (n + 1))
    simp only [eval_mul, eval_sub, eval_add, eval_natCast, eval_ofNat, eval_X, eval_one] at h
    push_cast at h
    linear_combination h
  have i02 : ∫ x in (-1 : ℝ)..1, P0.eval x * P2.eval x = 0 :=
    orth_legendre_orthogonal (by omega)
  have i31 : ∫ x in (-1 : ℝ)..1, P3.eval x * P1.eval x = 0 :=
    orth_legendre_orthogonal (by omega)
  have k1 : ((n : ℝ) + 2) * ∫ x in (-1 : ℝ)..1, P2.eval x ^ 2 =
      (2 * (n : ℝ) + 3) * (∫ x in (-1 : ℝ)..1, x * P1.eval x * P2.eval x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    have e : ∀ x : ℝ, ((n : ℝ) + 2) * P2.eval x ^ 2 = (2 * (n : ℝ) + 3) *
        (x * P1.eval x * P2.eval x) - ((n : ℝ) + 1) * (P0.eval x * P2.eval x) := by
      intro x; linear_combination P2.eval x * hb0 x
    simp_rw [e]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, i02, mul_zero, sub_zero]
    · exact (continuous_const.mul ((continuous_id.mul P1.continuous).mul
        P2.continuous)).intervalIntegrable _ _
    · exact (continuous_const.mul (P0.continuous.mul P2.continuous)).intervalIntegrable _ _
  have k2 : ((n : ℝ) + 2) * ∫ x in (-1 : ℝ)..1, P1.eval x ^ 2 =
      (2 * (n : ℝ) + 5) * (∫ x in (-1 : ℝ)..1, x * P1.eval x * P2.eval x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    have e : ∀ x : ℝ, ((n : ℝ) + 2) * P1.eval x ^ 2 = (2 * (n : ℝ) + 5) *
        (x * P1.eval x * P2.eval x) - ((n : ℝ) + 3) * (P3.eval x * P1.eval x) := by
      intro x; linear_combination P1.eval x * hb1 x
    simp_rw [e]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, i31, mul_zero, sub_zero]
    · exact (continuous_const.mul ((continuous_id.mul P1.continuous).mul
        P2.continuous)).intervalIntegrable _ _
    · exact (continuous_const.mul (P3.continuous.mul P1.continuous)).intervalIntegrable _ _
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  apply mul_left_cancel₀ hn.ne'
  linear_combination (2 * (n : ℝ) + 5) * k1 - (2 * (n : ℝ) + 3) * k2

/-- Hansen, §20.4, p. 710: `∫_{−1}^{1} pⱼ² = 2/(2j + 1)`. -/
theorem orth_legendre_sq_integral (j : ℕ) :
    ∫ x in (-1 : ℝ)..1, (orth_legendre j).eval x ^ 2 = 2 / (2 * (j : ℝ) + 1) := by
  have hsucc : ∀ m : ℕ, ∫ x in (-1 : ℝ)..1, (orth_legendre (m + 1)).eval x ^ 2 =
      2 / (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
    intro m
    induction m with
    | zero =>
      simp only [zero_add, orth_legendre_one, eval_X, integral_pow]
      norm_num
    | succ m ih =>
      have h := orth_legendre_norm_step m
      rw [ih] at h
      have h5 : (0 : ℝ) < 2 * (m : ℝ) + 5 := by positivity
      rw [show m + 1 + 1 = m + 2 from rfl]
      apply mul_left_cancel₀ h5.ne'
      rw [h]
      push_cast
      field_simp
      ring
  rcases j with _ | m
  · simp [orth_legendre_zero]; norm_num
  · exact hsucc m

/-- Hansen, §20.4, p. 710: the coefficient of `xʲ` in `pⱼ` is positive (so `pⱼ` has degree
exactly `j`); by the recurrence, `(n + 2)c_{n+2} = (2n + 3)c_{n+1}`. -/
theorem orth_legendre_coeff_self_pos (n : ℕ) : 0 < (orth_legendre n).coeff n := by
  have step : ∀ m : ℕ, ((m : ℝ) + 2) * (orth_legendre (m + 2)).coeff (m + 2) =
      (2 * (m : ℝ) + 3) * (orth_legendre (m + 1)).coeff (m + 1) := by
    intro m
    have hB : C ((m : ℝ) + 2) * orth_legendre (m + 2) = C (2 * (m : ℝ) + 3) *
        (X * orth_legendre (m + 1)) - C ((m : ℝ) + 1) * orth_legendre m := by
      have h := orth_legendre_bonnet m
      simp only [map_add, map_mul, map_natCast, map_ofNat, map_one]
      linear_combination h
    have h := congrArg (fun p => coeff p (m + 2)) hB
    simp only [coeff_sub, coeff_C_mul, show m + 2 = (m + 1) + 1 from rfl, coeff_X_mul] at h
    rw [coeff_eq_zero_of_natDegree_lt ((orth_legendre_natDegree_le m).trans_lt (by omega)),
      mul_zero, sub_zero] at h
    exact h
  have two : ∀ m : ℕ, 0 < (orth_legendre m).coeff m ∧
      0 < (orth_legendre (m + 1)).coeff (m + 1) := by
    intro m
    induction m with
    | zero => simp [orth_legendre_zero, orth_legendre_one]
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have h := step m
      have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have : 0 < ((m : ℝ) + 2) * (orth_legendre (m + 2)).coeff (m + 2) := by
        rw [h]; exact mul_pos (by positivity) ih.2
      exact pos_of_mul_pos_right this hm.le
  exact (two n).1

/-- Hansen, §20.4, p. 710: the matrix `A_K` of Legendre coefficients,
`(A_K)_{jℓ} = coeff of xˡ in pⱼ`, so that `X*_K(x) = A_K X_K(x)`. -/
noncomputable def orth_legendreMatrix (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  fun j l => (orth_legendre j).coeff l

/-- Hansen, §20.4, p. 710: the Legendre regressors are a linear transformation of the power
basis, `(p₀(x), …, p_{K−1}(x))′ = A_K X_K(x)`. -/
theorem orth_legendreMatrix_mulVec (K : ℕ) (x : ℝ) :
    orth_legendreMatrix K *ᵥ powerBasis K x = fun j : Fin K => (orth_legendre j).eval x := by
  funext j
  have hdeg : (orth_legendre j).natDegree < K :=
    (orth_legendre_natDegree_le j).trans_lt j.isLt
  rw [eval_eq_sum_range' hdeg,
    ← Fin.sum_univ_eq_sum_range (fun l => (orth_legendre j).coeff l * x ^ l) K]
  simp only [Matrix.mulVec, dotProduct, orth_legendreMatrix, powerBasis]

/-- Hansen, §20.4, p. 710: `A_K` is lower triangular. -/
theorem orth_legendreMatrix_lowerTriangular (K : ℕ) :
    (orth_legendreMatrix K).IsLowerTriangular := by
  intro j l hjl
  exact coeff_eq_zero_of_natDegree_lt ((orth_legendre_natDegree_le j).trans_lt hjl)

/-- Hansen, §20.4, p. 710: `A_K` is invertible (lower triangular with positive diagonal), so
`span{p₀, …, p_{K−1}} = span{1, x, …, x^{K−1}}` and the Legendre regressors give the same series
regression as the power basis. -/
theorem orth_legendreMatrix_det_pos (K : ℕ) : 0 < (orth_legendreMatrix K).det := by
  rw [Matrix.det_of_isLowerTriangular _ (orth_legendreMatrix_lowerTriangular K)]
  exact Finset.prod_pos fun j _ => orth_legendre_coeff_self_pos j

/-- Hansen, §20.4, p. 711: the (probabilists') Hermite polynomial `pⱼ = Heⱼ`, Mathlib's
`Polynomial.hermite` mapped to `ℝ` (`He₀ = 1`, `He_{n+1} = X Heₙ − He′ₙ`). -/
noncomputable def orth_hermite (j : ℕ) : ℝ[X] :=
  (hermite j).map (Int.castRingHom ℝ)

/-- Hansen, §20.4, p. 711 (proof step): `He_{n+1} = X Heₙ − He′ₙ` (Mathlib's `hermite_succ`). -/
theorem orth_hermite_succ (n : ℕ) :
    orth_hermite (n + 1) = X * orth_hermite n - derivative (orth_hermite n) := by
  simp only [orth_hermite, hermite_succ, Polynomial.map_sub, Polynomial.map_mul, map_X,
    derivative_map]

/-- Hansen, §20.4, p. 711: `p₀(x) = 1`. -/
theorem orth_hermite_zero : orth_hermite 0 = 1 := by
  simp [orth_hermite]

/-- Hansen, §20.4, p. 711: `p₁(x) = x`. -/
theorem orth_hermite_one : orth_hermite 1 = X := by
  rw [orth_hermite_succ, orth_hermite_zero]; simp

/-- Hansen, §20.4, p. 711: `p₂(x) = x² − 1`. -/
theorem orth_hermite_two : orth_hermite 2 = X ^ 2 - 1 := by
  rw [orth_hermite_succ, orth_hermite_one, derivative_X]; ring

/-- Hansen, §20.4, p. 711: `p₃(x) = x³ − 3x`. -/
theorem orth_hermite_three : orth_hermite 3 = X ^ 3 - 3 * X := by
  rw [orth_hermite_succ, orth_hermite_two]
  simp only [derivative_sub, derivative_X_pow, derivative_one, Nat.cast_ofNat, map_ofNat]
  ring

/-- Hansen, §20.4, p. 711 (proof step): `He′_{n+1} = (n + 1)Heₙ`. -/
theorem orth_hermite_derivative (n : ℕ) :
    derivative (orth_hermite (n + 1)) = ((n : ℝ[X]) + 1) * orth_hermite n := by
  induction n with
  | zero => simp [orth_hermite_one, orth_hermite_zero]
  | succ n ih =>
    rw [orth_hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, ih,
      orth_hermite_succ n]
    simp only [derivative_mul, derivative_add, derivative_natCast, derivative_one, zero_mul,
      zero_add, add_zero]
    push_cast
    ring

/-- Hansen, §20.4, p. 711: the recurrence `p_{n+2} = X p_{n+1} − (n + 1)pₙ`. -/
theorem orth_hermite_recurrence_succ (n : ℕ) :
    orth_hermite (n + 2) = X * orth_hermite (n + 1) - ((n : ℝ[X]) + 1) * orth_hermite n := by
  rw [orth_hermite_succ (n + 1), orth_hermite_derivative]

/-- Hansen, §20.4, p. 711: the recurrence `p_{j+1}(x) = x pⱼ(x) − j p_{j−1}(x)` for `j ≥ 1`. -/
theorem orth_hermite_recurrence {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    (orth_hermite (j + 1)).eval x =
      x * (orth_hermite j).eval x - j * (orth_hermite (j - 1)).eval x := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [orth_hermite_recurrence_succ n]
  simp only [eval_sub, eval_mul, eval_X, eval_add, eval_natCast, eval_one, Nat.add_sub_cancel]
  push_cast
  ring

/-- Hansen, §20.4, p. 711 (proof step): Miao's physicists' Hermite polynomials satisfy
`H_{n+1} = 2X Hₙ − H′ₙ`. -/
theorem orth_ni_hermite_succ (n : ℕ) :
    ni_hermite (n + 1) = 2 * X * ni_hermite n - derivative (ni_hermite n) := by
  simp only [ni_hermite, Function.iterate_succ_apply', ni_hermOp, derivative_C_mul, pow_succ,
    map_mul, map_neg, map_one]
  ring

/-- Hansen, §20.4, p. 711 (proof step): physicists' and probabilists' Hermite polynomials are
related by `Hₙ(y) = 2^{n/2} Heₙ(√2 y)` (Miao's `ni_hermite` against Mathlib's `hermite`). -/
theorem orth_ni_hermite_eq (n : ℕ) :
    ni_hermite n = C (√2 ^ n) * (orth_hermite n).comp (C √2 * X) := by
  have hs : (C √2 : ℝ[X]) * C √2 = 2 := by
    rw [← map_mul, Real.mul_self_sqrt (by norm_num), map_ofNat]
  induction n with
  | zero => simp [ni_hermite_zero, orth_hermite_zero]
  | succ n ih =>
    rw [orth_ni_hermite_succ, ih, orth_hermite_succ]
    simp only [derivative_comp, derivative_mul, derivative_C, derivative_X, sub_comp, mul_comp,
      X_comp, zero_mul, zero_add, mul_one, pow_succ, map_mul]
    linear_combination (-(X * C (√2 ^ n) * (orth_hermite n).comp (C √2 * X))) * hs

/-- Hansen, §20.4, p. 711 (proof step): `∫ Hᵢ Hⱼ e^{−y²} dy = 0` for `i ≠ j` (Miao's
`ni_hermite_orthogonal_low`). -/
theorem orth_ni_hermite_orthogonal {i j : ℕ} (hij : i ≠ j) :
    ∫ y, (ni_hermite i).eval y * (ni_hermite j).eval y * Real.exp (-y ^ 2) = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact ni_hermite_orthogonal_low j _ ((ni_hermite_natDegree_le i).trans_lt h)
  · rw [← ni_hermite_orthogonal_low i _ ((ni_hermite_natDegree_le j).trans_lt h)]
    congr 1
    funext y
    ring

/-- Hansen, §20.4, p. 711: the Hermite polynomials are orthogonal with respect to the standard
normal density, `E[pᵢ(Z)pⱼ(Z)] = 0` for `Z ∼ N(0, 1)` and `i ≠ j` (from Miao's
`ni_hermite_orthogonal_low` after the substitution `x = √2 y`). -/
theorem orth_hermite_orthogonal {i j : ℕ} (hij : i ≠ j) :
    ∫ x, (orth_hermite i).eval x * (orth_hermite j).eval x ∂(ProbabilityTheory.gaussianReal 0 1)
      = 0 := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  set g : ℝ → ℝ := fun x => (orth_hermite i).eval x * (orth_hermite j).eval x *
    Real.exp (-x ^ 2 / 2)
  have hs : (0 : ℝ) < √2 := by positivity
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : ∀ y, g (√2 * y) = (√2 ^ i * √2 ^ j)⁻¹ *
      ((ni_hermite i).eval y * (ni_hermite j).eval y * Real.exp (-y ^ 2)) := by
    intro y
    simp only [g, orth_ni_hermite_eq, eval_mul, eval_C, eval_comp, eval_X]
    have e : -(√2 * y) ^ 2 / 2 = -y ^ 2 := by rw [mul_pow, hs2]; ring
    rw [e]
    field_simp
  have hJ : ∫ x, g x = 0 := by
    have h := MeasureTheory.Measure.integral_comp_mul_left g √2
    simp only [key] at h
    rw [MeasureTheory.integral_const_mul, orth_ni_hermite_orthogonal hij, mul_zero] at h
    have hne : |(√2)⁻¹| ≠ 0 := by positivity
    exact (smul_eq_zero.mp h.symm).resolve_left hne
  have e : (fun x => ProbabilityTheory.gaussianPDFReal 0 1 x •
      ((orth_hermite i).eval x * (orth_hermite j).eval x)) =
      fun x => (√(2 * Real.pi))⁻¹ * g x := by
    funext x
    simp only [ProbabilityTheory.gaussianPDFReal, g, smul_eq_mul, NNReal.coe_one, mul_one,
      sub_zero]
    ring
  rw [e, MeasureTheory.integral_const_mul, hJ, mul_zero]

/-- Hansen, §20.4, p. 711 (proof step): `(2m)! = 2^m m! (2m − 1)‼`. -/
theorem orth_factorial_two_mul (m : ℕ) :
    ((2 * m).factorial : ℝ) = 2 ^ m * m.factorial * (2 * m - 1).doubleFactorial := by
  rcases m with _ | n
  · simp
  · have h := Nat.factorial_eq_mul_doubleFactorial (2 * n + 1)
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, Nat.doubleFactorial_two_mul] at h
    rw [h, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
    push_cast
    ring

/-- Hansen, §20.4, p. 711 (corrected): the explicit formula
`pⱼ(x) = j! Σ_{ℓ=0}^{⌊j/2⌋} (−1/2)^ℓ x^{j−2ℓ}/(ℓ!(j − 2ℓ)!)` (the book prints the exponent as
`ℓ − 2j`; see `orth_hermite_formula_printed_false`), from Mathlib's `coeff_hermite_explicit`. -/
theorem orth_hermite_formula (j : ℕ) (x : ℝ) :
    (orth_hermite j).eval x = j.factorial * ∑ l ∈ Finset.range (j / 2 + 1),
      (-1 / 2 : ℝ) ^ l * x ^ (j - 2 * l) / (l.factorial * (j - 2 * l).factorial) := by
  have hpoly : orth_hermite j = ∑ l ∈ Finset.range (j / 2 + 1),
      C ((j.factorial : ℝ) * (-1 / 2 : ℝ) ^ l / (l.factorial * (j - 2 * l).factorial)) *
        X ^ (j - 2 * l) := by
    ext k
    simp only [orth_hermite, coeff_map, eq_intCast, finsetSum_coeff, coeff_C_mul_X_pow]
    by_cases hk : k ≤ j ∧ Even (j - k)
    · obtain ⟨hkj, m, hm⟩ := hk
      have hj : j = 2 * m + k := by omega
      rw [Finset.sum_eq_single m]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
        subst hj
        rw [show 2 * m + k - 2 * m = k by omega, coeff_hermite_explicit]
        have hc := Nat.choose_mul_factorial_mul_factorial (n := 2 * m + k) (k := k) (by omega)
        rw [show 2 * m + k - k = 2 * m by omega] at hc
        have hc' : ((2 * m + k).factorial : ℝ) =
            ((2 * m + k).choose k : ℝ) * (k.factorial : ℝ) * ((2 * m).factorial : ℝ) := by
          rw [← hc]; push_cast; ring
        rw [hc', orth_factorial_two_mul]
        push_cast
        have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
        have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
        field_simp
        have h3 : (2 : ℝ) ^ m * (-(1 / 2)) ^ m = (-1) ^ m := by rw [← mul_pow]; norm_num
        linear_combination (-((2 * m + k).choose k : ℝ)) * h3
      · intro l hl hlm
        have := Finset.mem_range.mp hl
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      · intro hm'
        exact absurd (Finset.mem_range.mpr (by omega)) hm'
    · have hz : (hermite j).coeff k = 0 := by
        rcases Nat.lt_or_ge j k with hjk | hkj
        · exact coeff_hermite_of_lt hjk
        · apply coeff_hermite_of_odd_add
          have : ¬ Even (j - k) := fun h => hk ⟨hkj, h⟩
          rw [Nat.not_even_iff_odd] at this
          obtain ⟨r, hr⟩ := this
          exact ⟨r + k, by omega⟩
      rw [hz, Int.cast_zero]
      refine (Finset.sum_eq_zero fun l hl => ?_).symm
      have hl' := Finset.mem_range.mp hl
      refine ite_eq_right_of_eq_false _ _ (eq_false fun hkl => ?_)
      exact hk ⟨by omega, ⟨l, by omega⟩⟩
  rw [hpoly]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- Hansen, §20.4, p. 711, the formula as printed:
`j! Σ_{ℓ=0}^{⌊j/2⌋} (−1/2)^ℓ x^{ℓ−2j}/(ℓ!(j − 2ℓ)!)` (integer powers). -/
noncomputable def orth_hermite_printed (j : ℕ) (x : ℝ) : ℝ :=
  j.factorial * ∑ l ∈ Finset.range (j / 2 + 1),
    (-1 / 2 : ℝ) ^ l * x ^ ((l : ℤ) - 2 * j) / (l.factorial * (j - 2 * l).factorial)

/-- Hansen, §20.4, p. 711 (printed error): the printed Hermite formula is false; at `j = 2`,
`x = 2` it gives `−1/16`, while `p₂(2) = 2² − 1 = 3`. -/
theorem orth_hermite_formula_printed_false :
    orth_hermite_printed 2 2 = -1 / 16 ∧ (orth_hermite 2).eval 2 = 3 ∧
      orth_hermite_printed 2 2 ≠ (orth_hermite 2).eval 2 := by
  have h1 : orth_hermite_printed 2 2 = -1 / 16 := by
    simp [orth_hermite_printed, Finset.sum_range_succ]
    norm_num
  have h2 : (orth_hermite 2).eval 2 = 3 := by
    rw [orth_hermite_two]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Hansen, §20.4, p. 711: the Laguerre polynomial `pⱼ(x) = Σ_{ℓ=0}^{j} C(j, ℓ)(−x)^ℓ/ℓ!`
(coefficient form; see `orth_laguerre_eval`). -/
noncomputable def orth_laguerre (j : ℕ) : ℝ[X] :=
  ∑ l ∈ Finset.range (j + 1), C ((j.choose l : ℝ) * (-1) ^ l / l.factorial) * X ^ l

/-- Hansen, §20.4, p. 711: `pⱼ(x) = Σ_{ℓ=0}^{j} C(j, ℓ)(−x)^ℓ/ℓ!`. -/
theorem orth_laguerre_eval (j : ℕ) (x : ℝ) :
    (orth_laguerre j).eval x = ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * (-x) ^ l /
      l.factorial := by
  simp only [orth_laguerre, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  exact Finset.sum_congr rfl fun l _ => by rw [neg_pow]; ring

/-- Hansen, §20.4, p. 711 (proof step): the coefficient of `xᵏ` in `pⱼ` is
`C(j, k)(−1)ᵏ/k!`. -/
theorem orth_laguerre_coeff (j k : ℕ) :
    (orth_laguerre j).coeff k = (j.choose k : ℝ) * (-1) ^ k / k.factorial := by
  simp only [orth_laguerre, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by simpa using h)]
    simp

/-- Hansen, §20.4, p. 711 (proof step): `X p′_{n+1} = (n + 1)(p_{n+1} − pₙ)`. -/
theorem orth_laguerre_X_deriv (n : ℕ) :
    X * derivative (orth_laguerre (n + 1)) =
      ((n : ℝ[X]) + 1) * (orth_laguerre (n + 1) - orth_laguerre n) := by
  ext k
  rcases k with _ | k
  · simp [orth_laguerre_coeff]
  · rw [coeff_X_mul, coeff_derivative, show ((n : ℝ[X]) + 1) = C ((n : ℝ) + 1) by simp,
      coeff_C_mul, coeff_sub, orth_laguerre_coeff, orth_laguerre_coeff]
    have h1' : ((n : ℝ) + 1) * (n.choose k : ℝ) =
        ((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    have h2' : ((n + 1).choose (k + 1) : ℝ) = (n.choose k : ℝ) + (n.choose (k + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ n k
    linear_combination (-((-1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ))) * h1'
      - (((n : ℝ) + 1) * (-1) ^ (k + 1) / ((k + 1).factorial : ℝ)) * h2'

/-- Hansen, §20.4, p. 711 (proof step): `p′_{n+1} = p′ₙ − pₙ`. -/
theorem orth_laguerre_deriv_succ (n : ℕ) :
    derivative (orth_laguerre (n + 1)) = derivative (orth_laguerre n) - orth_laguerre n := by
  ext k
  rw [coeff_sub, coeff_derivative, coeff_derivative, orth_laguerre_coeff, orth_laguerre_coeff,
    orth_laguerre_coeff]
  have h2 : ((n + 1).choose (k + 1) : ℝ) = (n.choose k : ℝ) + (n.choose (k + 1) : ℝ) := by
    exact_mod_cast Nat.choose_succ_succ n k
  rw [h2, Nat.factorial_succ]
  push_cast
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  rw [pow_succ]
  ring

/-- Hansen, §20.4, p. 711: the recurrence `(n + 2)p_{n+2} = (2n + 3 − X)p_{n+1} − (n + 1)pₙ`
(the book's `(j + 1)p_{j+1} = (2j + 1 − x)pⱼ − j p_{j−1}` with `j = n + 1`). -/
theorem orth_laguerre_recurrence_succ (n : ℕ) :
    ((n : ℝ[X]) + 2) * orth_laguerre (n + 2) =
      (2 * (n : ℝ[X]) + 3 - X) * orth_laguerre (n + 1) - ((n : ℝ[X]) + 1) * orth_laguerre n := by
  have hi1 := orth_laguerre_X_deriv (n + 1)
  have hi0 := orth_laguerre_X_deriv n
  have hii := orth_laguerre_deriv_succ (n + 1)
  push_cast at hi1
  linear_combination -hi1 + hi0 + X * hii

/-- Hansen, §20.4, p. 711: the recurrence `(j + 1)p_{j+1}(x) = (2j + 1 − x)pⱼ(x) − j p_{j−1}(x)`
for `j ≥ 1`. -/
theorem orth_laguerre_recurrence {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    ((j : ℝ) + 1) * (orth_laguerre (j + 1)).eval x =
      (2 * (j : ℝ) + 1 - x) * (orth_laguerre j).eval x - j * (orth_laguerre (j - 1)).eval x := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have h := congrArg (eval x) (orth_laguerre_recurrence_succ n)
  simp only [eval_mul, eval_sub, eval_add, eval_natCast, eval_ofNat, eval_X, eval_one] at h
  simp only [Nat.add_sub_cancel]
  push_cast
  linear_combination h

/-- Hansen, §20.4, p. 711: `p₀ = 1`, `p₁(x) = 1 − x`. -/
theorem orth_laguerre_zero_one : orth_laguerre 0 = 1 ∧ orth_laguerre 1 = 1 - X := by
  constructor
  · simp [orth_laguerre]
  · simp [orth_laguerre, Finset.sum_range_succ]
    ring

/-- Hansen, §20.4, p. 711: `p₂(x) = (x² − 4x + 2)/2`. -/
theorem orth_laguerre_two (x : ℝ) : (orth_laguerre 2).eval x = (x ^ 2 - 4 * x + 2) / 2 := by
  simp [orth_laguerre_eval, Finset.sum_range_succ, Nat.choose, Nat.factorial]
  ring

/-- Hansen, §20.4, p. 711: `p₃(x) = (−x³ + 9x² − 18x + 6)/6`. -/
theorem orth_laguerre_three (x : ℝ) :
    (orth_laguerre 3).eval x = (-x ^ 3 + 9 * x ^ 2 - 18 * x + 6) / 6 := by
  simp [orth_laguerre_eval, Finset.sum_range_succ, Nat.choose, Nat.factorial]
  ring

/-- Hansen, §20.4, p. 711 (proof step): `(D − 1)ⁿ q = Σ_m C(n, m)(−1)^{n−m} Dᵐ q`
(binomial expansion of commuting operators), for Miao's operator `ni_lagOp = D − 1`. -/
theorem orth_lagOp_iterate (n : ℕ) (q : ℝ[X]) :
    ni_lagOp^[n] q = ∑ m ∈ Finset.range (n + 1),
      C ((-1 : ℝ) ^ (n - m) * (n.choose m : ℝ)) * derivative^[m] q := by
  set T : Module.End ℝ ℝ[X] := (derivative : ℝ[X] →ₗ[ℝ] ℝ[X])
  set U : Module.End ℝ ℝ[X] := algebraMap ℝ (Module.End ℝ ℝ[X]) (-1)
  have hT : ⇑(T + U) = ni_lagOp := by
    funext p
    simp only [T, U, ni_lagOp, LinearMap.add_apply, Module.algebraMap_end_apply, neg_smul,
      one_smul, sub_eq_add_neg]
  have hc : Commute T U := (Algebra.commutes (-1 : ℝ) T).symm
  rw [← hT, ← Module.End.coe_pow, hc.add_pow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← map_pow, ← map_natCast (algebraMap ℝ (Module.End ℝ ℝ[X])), mul_assoc, ← map_mul,
    Module.End.mul_apply, Module.algebraMap_end_apply, LinearMap.map_smul, Module.End.pow_apply,
    smul_eq_C_mul]

/-- Hansen, §20.4, p. 711: the book's Laguerre polynomial is Rodrigues' Laguerre polynomial
`(1/n!) (D − 1)ⁿ Xⁿ` of Miao (`Miao.NumericalMethods.ni_laguerre`). -/
theorem orth_laguerre_eq_ni (n : ℕ) : orth_laguerre n = ni_laguerre n := by
  rw [ni_laguerre, orth_lagOp_iterate]
  simp only [iterate_derivative_X_pow_eq_smul, smul_eq_C_mul]
  rw [← Finset.sum_range_reflect, Finset.mul_sum, orth_laguerre]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [show n + 1 - 1 - l = n - l by omega, Nat.sub_sub_self hl', Nat.choose_symm hl']
  have hd := Nat.factorial_mul_descFactorial (n := n) (k := n - l) (by omega)
  rw [Nat.sub_sub_self hl'] at hd
  have hd' : (n.descFactorial (n - l) : ℝ) = n.factorial / l.factorial := by
    rw [← hd]; push_cast; field_simp
  rw [hd']
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  simp only [← mul_assoc, ← map_mul]
  congr 2
  field_simp

/-- Hansen, §20.4, p. 711: the Laguerre polynomials are orthogonal with respect to the
exponential density on `[0, ∞)`, `∫_0^∞ pᵢ pⱼ e^{−x} dx = 0` for `i ≠ j` (Miao's
`ni_laguerre_orthogonal`). -/
theorem orth_laguerre_orthogonal {i j : ℕ} (hij : i ≠ j) :
    ∫ x in Set.Ioi (0 : ℝ), (orth_laguerre i).eval x * (orth_laguerre j).eval x *
      Real.exp (-x) = 0 := by
  simp only [orth_laguerre_eq_ni]
  exact ni_laguerre_orthogonal i j hij

end Hansen.SeriesRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Regressor bounds (§20.9)

Hansen, *Econometrics* (2022), §20.9, pp. 717–718.

The regressor space is any measurable space `S`, `μ` the law of `X`, and `b : S → k → ℝ` the
basis `X_K(·)`; `Q_K = E[X_K X_K′]` is Chapter 2's `Hansen.ConditionalExpectation.qXX μ b`.
`zetaSq`, `zeta` are (20.15) and `zetaSup` is (20.16) (a supremum over a set `A`, meaningful for
bounded `ζ_K(·)`).

Proved: (20.16)–(20.17) (`eq_20_16`, `eq_20_17`); `ζ_K(x)² ≥ 0`; the Christoffel
characterisation `(X_K(x)′β)² ≤ ζ_K(x)² β′Q_Kβ` for `Q_K > 0` with equality at
`β = Q_K⁻¹X_K(x)` (`regb_christoffel`, `regb_christoffel_eq`); invariance of `ζ_K(x)` under
`X_K ↦ A X_K` for invertible `A` (`regb_zetaSq_mulVec`, "invariant to rescaling or linear
rotations"); `E[ζ_K(X)²] = K` (`regb_integral_zetaSq`); `ζ_K(x) ≥ 1` when one regressor is the
constant `1` (`regb_one_le_zeta`); for the power basis and `X ∼ U[−1, 1]`,
`ζ_K(x)² = Σ_{j<K}(2j + 1)pⱼ(x)²` (orthonormal Legendre basis and invariance) and `ζ_K = K`,
attained at `x = 1` (`regb_zetaSup_powerBasis_uniform`); Nikolskii's inequality
`sup_{[a,b]} m² ≤ (K²/(b − a)) ∫_a^b m²` for polynomials of degree `< K` (`regb_nikolskii_Icc`);
**Theorem 20.3.1** (`theorem_20_3_poly`, `theorem_20_3_poly_sup`): if `X` is concentrated on
`[a, b]` and its law dominates `c · Lebesgue` there (density `≥ c > 0`), then
`ζ_K(x) ≤ K/√(c(b − a))`, i.e. `ζ_K = O(K)`; the hypotheses hold for `U[−1, 1]`
(`regb_theorem_20_3_poly_uniform`).

Departures and omissions: the uniform example is stated for `U[−1, 1]` (the book uses
`U[0, 1]`; the two are related by the affine reparametrisation `x ↦ 2x − 1`, which maps the power
basis by an invertible matrix). Theorem 20.3.1 needs only a finite measure. **Theorem 20.3.2**
(splines, `ζ_K = O(K^{1/2})`, Newey 1997, Theorem 4) is not formalised (it needs the local
stability of B-spline bases). The numerical claims of Figure 20.4 (`ζ_K(x) ≈ 3` in the interior,
`ζ_K = 7.4` for the quadratic spline) are numerical and not formalised; its polynomial value
`ζ_K = 10` for `K = 10` is the case `K = 10` of `regb_zetaSup_powerBasis_uniform`.
-/

open MeasureTheory Matrix Polynomial

namespace Hansen.SeriesRegression

open Hansen.ConditionalExpectation

variable {S : Type*} [MeasurableSpace S] {k : Type*} [Fintype k] [DecidableEq k]

/-- Hansen, (20.15), p. 717: the squared normalised regressor length
`ζ_K(x)² = X_K(x)′Q_K⁻¹X_K(x)` with `Q_K = E[X_K X_K′]` (`qXX μ b` for the law `μ` of `X`). -/
noncomputable def zetaSq (μ : Measure S) (b : S → k → ℝ) (x : S) : ℝ :=
  b x ⬝ᵥ ((qXX μ b)⁻¹ *ᵥ b x)

/-- Hansen, (20.15), p. 717: the normalised regressor length
`ζ_K(x) = (X_K(x)′Q_K⁻¹X_K(x))^{1/2}`. -/
noncomputable def zeta (μ : Measure S) (b : S → k → ℝ) (x : S) : ℝ :=
  √(zetaSq μ b x)

/-- Hansen, (20.16), p. 717: the maximal normalised length `ζ_K = sup_{x ∈ A} ζ_K(x)` over a set
`A` (the support); meaningful when `ζ_K(·)` is bounded on `A`. -/
noncomputable def zetaSup (μ : Measure S) (b : S → k → ℝ) (A : Set S) : ℝ :=
  sSup (zeta μ b '' A)

/-- Hansen, (20.16), p. 717: `ζ_K(x) ≤ ζ_K` for every `x` in the set (bounded case). -/
theorem eq_20_16 {μ : Measure S} {b : S → k → ℝ} {A : Set S} (hbdd : BddAbove (zeta μ b '' A))
    {x : S} (hx : x ∈ A) : zeta μ b x ≤ zetaSup μ b A :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- Hansen, (20.17), p. 717: if `X` lies in `A` almost surely, then
`(X_K′Q_K⁻¹X_K)^{1/2} ≤ ζ_K` for (almost) all realisations. -/
theorem eq_20_17 {μ : Measure S} {b : S → k → ℝ} {A : Set S} (hA : ∀ᵐ x ∂μ, x ∈ A)
    (hbdd : BddAbove (zeta μ b '' A)) : ∀ᵐ x ∂μ, zeta μ b x ≤ zetaSup μ b A :=
  hA.mono fun _ hx => eq_20_16 hbdd hx

/-- Hansen, (20.15), p. 717: `ζ_K(x)² ≥ 0` when the regressors are square integrable
(`Q_K⁻¹` is positive semi-definite). -/
theorem regb_zetaSq_nonneg {μ : Measure S} {b : S → k → ℝ}
    (hb : ∀ i, MemLp (fun x => b x i) 2 μ) (x : S) : 0 ≤ zetaSq μ b x := by
  have h := (qXX_posSemidef hb).inv.dotProduct_mulVec_nonneg (b x)
  simp only [star_trivial] at h
  exact h

/-- Hansen, (20.15), p. 717: `(ζ_K(x))² = X_K(x)′Q_K⁻¹X_K(x)` for square-integrable
regressors. -/
theorem regb_zeta_sq {μ : Measure S} {b : S → k → ℝ}
    (hb : ∀ i, MemLp (fun x => b x i) 2 μ) (x : S) : zeta μ b x ^ 2 = zetaSq μ b x :=
  Real.sq_sqrt (regb_zetaSq_nonneg hb x)

omit [Fintype k] [DecidableEq k] in
/-- Hansen, §20.9, p. 717 (proof step): Cauchy–Schwarz in the metric of a positive definite
`Q`: `(v′β)² ≤ (v′Q⁻¹v)(β′Qβ)`. -/
theorem regb_cauchySchwarz [Fintype k] [DecidableEq k] {Q : Matrix k k ℝ} (hQ : Q.PosDef)
    (v β : k → ℝ) : (v ⬝ᵥ β) ^ 2 ≤ (v ⬝ᵥ (Q⁻¹ *ᵥ v)) * (β ⬝ᵥ (Q *ᵥ β)) := by
  have hT : Qᵀ = Q := by
    have := hQ.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hu : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  set u := Q⁻¹ *ᵥ v with hu_def
  have hQu : Q *ᵥ u = v := by rw [hu_def, mulVec_mulVec, mul_nonsing_inv Q hu, one_mulVec]
  have huw : ∀ w, u ⬝ᵥ (Q *ᵥ w) = v ⬝ᵥ w := fun w => by
    rw [lp_dot_symm hT u w, hQu, dotProduct_comm]
  have hwu : ∀ w, w ⬝ᵥ (Q *ᵥ u) = v ⬝ᵥ w := fun w => by rw [hQu, dotProduct_comm]
  set z := v ⬝ᵥ u with hz
  set d := v ⬝ᵥ β with hd
  set B := β ⬝ᵥ (Q *ᵥ β) with hB
  have hz0 : 0 ≤ z := by
    have := hQ.posSemidef.dotProduct_mulVec_nonneg u
    simp only [star_trivial] at this
    rw [huw u] at this
    rw [hz]
    exact this
  have hw := hQ.posSemidef.dotProduct_mulVec_nonneg (z • β - d • u)
  simp only [star_trivial, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul] at hw
  rw [huw, hwu, huw, ← hB, ← hd, ← hz] at hw
  rcases hz0.eq_or_lt with h0 | hpos
  · have hu0 : u = 0 := by
      by_contra hne
      have := hQ.dotProduct_mulVec_pos hne
      simp only [star_trivial] at this
      rw [huw u, show v ⬝ᵥ u = z from rfl, ← h0] at this
      exact lt_irrefl 0 this
    have hv0 : v = 0 := by rw [← hQu, hu0, mulVec_zero]
    have : d = 0 := by rw [hd, hv0, zero_dotProduct]
    rw [this, ← h0]
    simp
  · have : 0 ≤ z * (z * B - d ^ 2) := by nlinarith
    have h2 : 0 ≤ z * B - d ^ 2 := nonneg_of_mul_nonneg_right this hpos
    linarith

/-- Hansen, (20.15), p. 717 (Christoffel characterisation): for `Q_K > 0`,
`(X_K(x)′β)² ≤ ζ_K(x)² · E[(X_K′β)²] = ζ_K(x)² · β′Q_Kβ` for every `β`. -/
theorem regb_christoffel {μ : Measure S} {b : S → k → ℝ} (hb : ∀ i, MemLp (fun x => b x i) 2 μ)
    (hQ : (qXX μ b).PosDef) (x : S) (β : k → ℝ) :
    (b x ⬝ᵥ β) ^ 2 ≤ zetaSq μ b x * ∫ y, (b y ⬝ᵥ β) ^ 2 ∂μ := by
  rw [← qXX_quad hb β]
  exact regb_cauchySchwarz hQ (b x) β

/-- Hansen, (20.15), p. 717 (Christoffel characterisation, equality): the bound
`(X_K(x)′β)² ≤ ζ_K(x)² β′Q_Kβ` is attained at `β = Q_K⁻¹X_K(x)`, so
`ζ_K(x)² = max_{β ≠ 0} (X_K(x)′β)²/β′Q_Kβ`. -/
theorem regb_christoffel_eq {μ : Measure S} {b : S → k → ℝ} (hQ : IsUnit (qXX μ b).det)
    (x : S) : (b x ⬝ᵥ ((qXX μ b)⁻¹ *ᵥ b x)) ^ 2 = zetaSq μ b x *
      (((qXX μ b)⁻¹ *ᵥ b x) ⬝ᵥ (qXX μ b *ᵥ ((qXX μ b)⁻¹ *ᵥ b x))) := by
  rw [mulVec_mulVec, mul_nonsing_inv _ hQ, one_mulVec, dotProduct_comm _ (b x), zetaSq, sq]

omit [DecidableEq k] in
/-- Hansen, §20.9, p. 717 (proof step): `Q` for the transformed regressors `A X_K` is
`A Q_K A′`. -/
theorem regb_qXX_mulVec {μ : Measure S} {b : S → k → ℝ} (hb : ∀ i, MemLp (fun x => b x i) 2 μ)
    (A : Matrix k k ℝ) : qXX μ (fun x => A *ᵥ b x) = A * qXX μ b * Aᵀ := by
  ext i j
  have e : (fun x => (A *ᵥ b x) i * (A *ᵥ b x) j) =
      fun x => (b x ⬝ᵥ fun l => A i l) * (b x ⬝ᵥ fun l => A j l) := by
    funext x
    simp only [mulVec, dotProduct_comm]
  simp only [qXX]
  rw [e, lp_integral_dot_mul hb (lp_memLp_dot hb _)]
  simp only [lp_integral_mul_dot hb]
  simp only [mulVec, dotProduct, mul_apply, transpose_apply, qXX, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Hansen, §20.9, p. 717: `ζ_K(x)` is invariant to nonsingular linear transformations of the
regressors ("invariant to rescaling `X_K` or linear rotations"): `ζ` for `A X_K` equals `ζ` for
`X_K` when `A` is invertible. -/
theorem regb_zetaSq_mulVec {μ : Measure S} {b : S → k → ℝ}
    (hb : ∀ i, MemLp (fun x => b x i) 2 μ) {A : Matrix k k ℝ} (hA : IsUnit A.det) (x : S) :
    zetaSq μ (fun y => A *ᵥ b y) x = zetaSq μ b x := by
  have hAA : A⁻¹ *ᵥ (A *ᵥ b x) = b x := by
    rw [mulVec_mulVec, nonsing_inv_mul A hA, one_mulVec]
  simp only [zetaSq]
  rw [regb_qXX_mulVec hb, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mulVec_mulVec,
    ← mulVec_mulVec, hAA, dotProduct_mulVec, ← transpose_nonsing_inv, vecMul_transpose, hAA]

/-- Hansen, §20.9, p. 717: `ζ_K(x)` is invariant to nonsingular linear transformations. -/
theorem regb_zeta_mulVec {μ : Measure S} {b : S → k → ℝ}
    (hb : ∀ i, MemLp (fun x => b x i) 2 μ) {A : Matrix k k ℝ} (hA : IsUnit A.det) (x : S) :
    zeta μ (fun y => A *ᵥ b y) x = zeta μ b x := by
  rw [zeta, zeta, regb_zetaSq_mulVec hb hA]

/-- Hansen, §20.9, p. 717: `E[ζ_K(X)²] = E[X_K′Q_K⁻¹X_K] = tr(Q_K⁻¹Q_K) = K` when `Q_K` is
invertible. -/
theorem regb_integral_zetaSq {μ : Measure S} {b : S → k → ℝ}
    (hb : ∀ i, MemLp (fun x => b x i) 2 μ) (hQ : IsUnit (qXX μ b).det) :
    ∫ x, zetaSq μ b x ∂μ = Fintype.card k := by
  set Q := qXX μ b with hQdef
  have e : (fun x => zetaSq μ b x) = fun x => ∑ i, b x i * (b x ⬝ᵥ fun j => Q⁻¹ i j) := by
    funext x
    simp only [zetaSq, dotProduct, mulVec, ← hQdef]
    exact Finset.sum_congr rfl fun i _ => by
      congr 1
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [e, integral_finsetSum]
  swap
  · intro i _
    exact (hb i).integrable_mul (lp_memLp_dot hb _)
  simp only [lp_integral_mul_dot hb, ← hQdef]
  have hT : ∀ i j, Q i j = Q j i := fun i j => by
    rw [← transpose_apply Q j i, hQdef, qXX_transpose]
  have h1 : ∀ i, (Q *ᵥ fun j => Q⁻¹ i j) i = 1 := by
    intro i
    have := congrFun (congrFun (nonsing_inv_mul Q hQ) i) i
    rw [one_apply_eq, mul_apply] at this
    rw [← this]
    simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [hT, mul_comm]
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Hansen, §20.9, p. 717 (used for (20.57)): if one regressor is the constant `1` and `μ` is a
probability measure, then `ζ_K(x) ≥ 1` (Christoffel bound with `β` the unit vector of that
coordinate, for which `β′Q_Kβ = E[1] = 1`). -/
theorem regb_one_le_zeta {μ : Measure S} [IsProbabilityMeasure μ] {b : S → k → ℝ}
    (hb : ∀ i, MemLp (fun x => b x i) 2 μ) (hQ : (qXX μ b).PosDef) {i₀ : k}
    (h1 : ∀ x, b x i₀ = 1) (x : S) : 1 ≤ zeta μ b x := by
  have h := regb_christoffel hb hQ x (Pi.single i₀ 1)
  simp only [dotProduct_single, h1, mul_one, one_pow, integral_const, probReal_univ,
    smul_eq_mul] at h
  rw [zeta, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt h

/-- Hansen, §20.9, p. 718: the uniform distribution `U[−1, 1]`, density `1/2` on `[−1, 1]`. -/
noncomputable def regb_uniform : Measure ℝ :=
  (1 / 2 : NNReal) • volume.restrict (Set.Icc (-1 : ℝ) 1)

/-- Hansen, §20.9, p. 718: `U[−1, 1]` is a probability measure. -/
theorem regb_uniform_isProbabilityMeasure : IsProbabilityMeasure regb_uniform := by
  constructor
  simp only [regb_uniform, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc]
  rw [ENNReal.smul_def]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Hansen, §20.9, p. 718: `E f(X) = ½∫_{−1}^{1} f` for `X ∼ U[−1, 1]`. -/
theorem regb_integral_uniform (f : ℝ → ℝ) :
    ∫ x, f x ∂regb_uniform = (1 / 2) * ∫ x in (-1 : ℝ)..1, f x := by
  rw [regb_uniform, integral_smul_nnreal_measure, intervalIntegral.integral_of_le (by norm_num),
    ← integral_Icc_eq_integral_Ioc, NNReal.smul_def, smul_eq_mul]
  norm_num

/-- Hansen, §20.9, p. 718: `X ∼ U[−1, 1]` lies in `[−1, 1]` almost surely. -/
theorem regb_uniform_ae_mem : ∀ᵐ x ∂regb_uniform, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [regb_uniform]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

/-- Hansen, §20.9, p. 717 (proof step): a continuous function of a regressor concentrated on a
compact interval is square integrable (finite measure). -/
theorem regb_memLp_of_continuous {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (h : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) {f : ℝ → ℝ} (hf : Continuous f) : MemLp f 2 μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (h.mono fun x hx => hC x hx)

/-- Hansen, §20.9, p. 718 (proof step): the orthonormal Legendre regressors
`X*_K(x) = (√(2j + 1) pⱼ(x))_{j < K}` (orthonormal under `U[−1, 1]`). -/
noncomputable def regb_legendreONB (K : ℕ) (x : ℝ) : Fin K → ℝ :=
  fun j => √(2 * (j : ℝ) + 1) * (orth_legendre j).eval x

/-- Hansen, §20.9, p. 718 (proof step): `X*_K = D A_K X_K` with `D = diag(√(2j + 1))` and
`A_K` the Legendre coefficient matrix. -/
noncomputable def regb_legendreONBMatrix (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  diagonal (fun j : Fin K => √(2 * (j : ℝ) + 1)) * orth_legendreMatrix K

/-- Hansen, §20.9, p. 718 (proof step): `X*_K(x) = D A_K X_K(x)`. -/
theorem regb_legendreONB_eq_mulVec (K : ℕ) (x : ℝ) :
    regb_legendreONB K x = regb_legendreONBMatrix K *ᵥ powerBasis K x := by
  rw [regb_legendreONBMatrix, ← mulVec_mulVec, orth_legendreMatrix_mulVec]
  funext j
  simp only [regb_legendreONB, mulVec_diagonal]

/-- Hansen, §20.9, p. 718 (proof step): `D A_K` is invertible. -/
theorem regb_legendreONBMatrix_isUnit (K : ℕ) : IsUnit (regb_legendreONBMatrix K).det := by
  rw [regb_legendreONBMatrix, det_mul, det_diagonal]
  refine IsUnit.mk0 _ (mul_ne_zero ?_ (orth_legendreMatrix_det_pos K).ne')
  exact Finset.prod_ne_zero_iff.mpr fun j _ => (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Hansen, §20.9, p. 718 (proof step): the orthonormal Legendre regressors have
`Q*_K = E[X*_K X*_K′] = I_K` under `U[−1, 1]`. -/
theorem regb_qXX_legendreONB (K : ℕ) : qXX regb_uniform (regb_legendreONB K) = 1 := by
  ext i j
  simp only [qXX, regb_integral_uniform, regb_legendreONB]
  have e : (fun x : ℝ => √(2 * (i : ℝ) + 1) * (orth_legendre i).eval x *
      (√(2 * (j : ℝ) + 1) * (orth_legendre j).eval x)) = fun x =>
      (√(2 * (i : ℝ) + 1) * √(2 * (j : ℝ) + 1)) *
        ((orth_legendre i).eval x * (orth_legendre j).eval x) := by
    funext x; ring
  rw [e, intervalIntegral.integral_const_mul, one_apply]
  split_ifs with h
  · subst h
    have hsq : ∀ x : ℝ, (orth_legendre i).eval x * (orth_legendre i).eval x =
        (orth_legendre i).eval x ^ 2 := fun x => (sq _).symm
    simp_rw [hsq]
    rw [orth_legendre_sq_integral, Real.mul_self_sqrt (by positivity)]
    have : (0 : ℝ) < 2 * (i : ℝ) + 1 := by positivity
    field_simp
  · rw [orth_legendre_orthogonal (fun hij => h (Fin.ext hij))]
    ring

/-- Hansen, §20.9, p. 718 (proof step): the power-basis coordinates are square integrable under
`U[−1, 1]`. -/
theorem regb_memLp_powerBasis_uniform (K : ℕ) (i : Fin K) :
    MemLp (fun x => powerBasis K x i) 2 regb_uniform := by
  have : IsProbabilityMeasure regb_uniform := regb_uniform_isProbabilityMeasure
  exact regb_memLp_of_continuous regb_uniform_ae_mem (by unfold powerBasis; fun_prop)

/-- Hansen, §20.9, p. 718: for the power basis and `X ∼ U[−1, 1]`,
`ζ_K(x)² = Σ_{j<K} (2j + 1)pⱼ(x)²` (by invariance, computed with the orthonormal Legendre
basis). -/
theorem regb_zetaSq_powerBasis_uniform (K : ℕ) (x : ℝ) :
    zetaSq regb_uniform (powerBasis K) x =
      ∑ j : Fin K, (2 * (j : ℝ) + 1) * (orth_legendre j).eval x ^ 2 := by
  rw [← regb_zetaSq_mulVec (regb_memLp_powerBasis_uniform K) (regb_legendreONBMatrix_isUnit K)]
  have e : (fun y => regb_legendreONBMatrix K *ᵥ powerBasis K y) = regb_legendreONB K := by
    funext y; rw [regb_legendreONB_eq_mulVec]
  rw [e, zetaSq, regb_qXX_legendreONB, inv_one, one_mulVec]
  simp only [dotProduct, regb_legendreONB]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show √(2 * (j : ℝ) + 1) * (orth_legendre j).eval x *
      (√(2 * (j : ℝ) + 1) * (orth_legendre j).eval x) =
      (√(2 * (j : ℝ) + 1) * √(2 * (j : ℝ) + 1)) * (orth_legendre j).eval x ^ 2 by ring,
    Real.mul_self_sqrt (by positivity)]

/-- Hansen, §20.9, p. 718 (proof step): `Σ_{j<K} (2j + 1) = K²`. -/
theorem regb_sum_odd (K : ℕ) : ∑ j : Fin K, (2 * (j : ℝ) + 1) = (K : ℝ) ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => 2 * (j : ℝ) + 1) K]
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Hansen, §20.9, p. 718: for the power basis and `X ∼ U[−1, 1]`, `ζ_K(x)² ≤ K²` on the
support (using `|pⱼ| ≤ 1`). -/
theorem regb_zetaSq_powerBasis_uniform_le (K : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    zetaSq regb_uniform (powerBasis K) x ≤ (K : ℝ) ^ 2 := by
  rw [regb_zetaSq_powerBasis_uniform, ← regb_sum_odd]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : (orth_legendre j).eval x ^ 2 ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mpr (orth_legendre_abs_le_one j hx)
  have h2 : (0 : ℝ) ≤ 2 * (j : ℝ) + 1 := by positivity
  nlinarith

/-- Hansen, §20.9, p. 718: for the power basis and `X ∼ U[−1, 1]`, `ζ_K(x) ≤ K` on the
support. -/
theorem regb_zeta_powerBasis_uniform_le (K : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    zeta regb_uniform (powerBasis K) x ≤ K := by
  have h := regb_zetaSq_powerBasis_uniform_le K hx
  rw [zeta, ← Real.sqrt_sq (Nat.cast_nonneg K)]
  exact Real.sqrt_le_sqrt h

/-- Hansen, §20.9, p. 718: for the power basis and `X ∼ U[−1, 1]`, `ζ_K(1) = K`
(`pⱼ(1) = 1`). -/
theorem regb_zeta_powerBasis_uniform_one (K : ℕ) : zeta regb_uniform (powerBasis K) 1 = K := by
  rw [zeta, regb_zetaSq_powerBasis_uniform]
  simp only [orth_legendre_eval_one, one_pow, mul_one]
  rw [regb_sum_odd, Real.sqrt_sq (Nat.cast_nonneg K)]

/-- Hansen, §20.9, p. 718: "when `X` is uniformly distributed … `ζ_K = K`": for the power basis
and `X ∼ U[−1, 1]`, `ζ_K = sup_{x ∈ [−1, 1]} ζ_K(x) = K`, attained at the endpoint `x = 1`. -/
theorem regb_zetaSup_powerBasis_uniform (K : ℕ) :
    zetaSup regb_uniform (powerBasis K) (Set.Icc (-1) 1) = K := by
  refine IsGreatest.csSup_eq ⟨⟨1, ⟨by norm_num, le_rfl⟩, regb_zeta_powerBasis_uniform_one K⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact regb_zeta_powerBasis_uniform_le K hx

/-- Hansen, Theorem 20.3, p. 718 (proof step; Nikolskii's inequality on `[−1, 1]`): for a
polynomial `m(x) = X_K(x)′β` of degree `< K` and `t ∈ [−1, 1]`,
`m(t)² ≤ (K²/2) ∫_{−1}^{1} m²` (Christoffel bound for the orthonormal Legendre basis). -/
theorem regb_nikolskii {K : ℕ} (β : Fin K → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (powerBasis K t ⬝ᵥ β) ^ 2 ≤
      (K : ℝ) ^ 2 / 2 * ∫ y in (-1 : ℝ)..1, (powerBasis K y ⬝ᵥ β) ^ 2 := by
  have : IsProbabilityMeasure regb_uniform := regb_uniform_isProbabilityMeasure
  have hM := regb_legendreONBMatrix_isUnit K
  set M := regb_legendreONBMatrix K
  set γ := (M⁻¹)ᵀ *ᵥ β
  have hγ : ∀ y, regb_legendreONB K y ⬝ᵥ γ = powerBasis K y ⬝ᵥ β := fun y => by
    rw [regb_legendreONB_eq_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
      nonsing_inv_mul _ hM, one_mulVec]
  have hb : ∀ i, MemLp (fun x => regb_legendreONB K x i) 2 regb_uniform := fun i =>
    regb_memLp_of_continuous regb_uniform_ae_mem (by unfold regb_legendreONB; fun_prop)
  have hQ : (qXX regb_uniform (regb_legendreONB K)).PosDef := by
    rw [regb_qXX_legendreONB]; exact PosDef.one
  have h := regb_christoffel hb hQ t γ
  have e : regb_legendreONB K = fun y => M *ᵥ powerBasis K y := by
    funext y; rw [regb_legendreONB_eq_mulVec]
  have hz' : zetaSq regb_uniform (regb_legendreONB K) t =
      zetaSq regb_uniform (powerBasis K) t := by
    rw [e]; exact regb_zetaSq_mulVec (regb_memLp_powerBasis_uniform K) hM t
  rw [hz'] at h
  simp only [hγ, regb_integral_uniform] at h
  have hz := regb_zetaSq_powerBasis_uniform_le K ht
  have hI : 0 ≤ ∫ y in (-1 : ℝ)..1, (powerBasis K y ⬝ᵥ β) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  calc (powerBasis K t ⬝ᵥ β) ^ 2
      ≤ zetaSq regb_uniform (powerBasis K) t *
          (1 / 2 * ∫ y in (-1 : ℝ)..1, (powerBasis K y ⬝ᵥ β) ^ 2) := h
    _ ≤ (K : ℝ) ^ 2 * (1 / 2 * ∫ y in (-1 : ℝ)..1, (powerBasis K y ⬝ᵥ β) ^ 2) :=
        mul_le_mul_of_nonneg_right hz (by positivity)
    _ = _ := by ring

/-- Hansen, Theorem 20.3, p. 718 (proof step; Nikolskii's inequality on `[a, b]`): for a
polynomial `m(x) = X_K(x)′β` of degree `< K` and `x ∈ [a, b]`,
`m(x)² ≤ (K²/(b − a)) ∫_a^b m²` (affine change of variables). -/
theorem regb_nikolskii_Icc {a b : ℝ} (hab : a < b) {K : ℕ} (β : Fin K → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    (powerBasis K x ⬝ᵥ β) ^ 2 ≤ (K : ℝ) ^ 2 / (b - a) * ∫ y in a..b, (powerBasis K y ⬝ᵥ β) ^ 2 := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp
  have hba : 0 < b - a := sub_pos.mpr hab
  set p : ℝ[X] := ∑ j : Fin K, C (β j) * X ^ (j : ℕ)
  have hp : ∀ y, powerBasis K y ⬝ᵥ β = p.eval y := fun y => basics_powerBasis_dot_eq_eval K β y
  have hpdeg : p.natDegree ≤ K - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (by have := j.isLt; omega)
  set s : ℝ := (b - a) / 2
  set m : ℝ := (a + b) / 2
  set q : ℝ[X] := p.comp (C s * X + C m)
  have hqdeg : q.natDegree < K := by
    have h1 : q.natDegree ≤ p.natDegree * (C s * X + C m).natDegree := natDegree_comp_le
    have h2 : (C s * X + C m).natDegree ≤ 1 := natDegree_linear_le
    have h3 : p.natDegree * (C s * X + C m).natDegree ≤ p.natDegree :=
      (Nat.mul_le_mul_left _ h2).trans (by rw [mul_one])
    omega
  obtain ⟨β', hβ'⟩ := basics_exists_powerBasis_of_natDegree_lt hqdeg
  have hq : ∀ t, q.eval t = p.eval (s * t + m) := fun t => by
    simp only [q, eval_comp, eval_add, eval_mul, eval_C, eval_X]
  set t : ℝ := (2 * x - a - b) / (b - a)
  have hst : s * t + m = x := by
    simp only [s, t, m]; field_simp; ring
  have ht : t ∈ Set.Icc (-1 : ℝ) 1 := by
    simp only [t, Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hba]; linarith [hx.1]
    · rw [div_le_iff₀ hba]; linarith [hx.2]
  have hN := regb_nikolskii β' ht
  simp only [hβ', hq, hst] at hN
  have hs0 : s ≠ 0 := by simp only [s]; positivity
  have hint : ∫ y in (-1 : ℝ)..1, p.eval (s * y + m) ^ 2 = s⁻¹ * ∫ y in a..b, p.eval y ^ 2 := by
    rw [intervalIntegral.integral_comp_mul_add (fun y => p.eval y ^ 2) hs0, smul_eq_mul]
    congr 2
    · simp only [s, m]; ring
    · simp only [s, m]; ring
  rw [hint] at hN
  simp only [hp]
  calc p.eval x ^ 2 ≤ (K : ℝ) ^ 2 / 2 * (s⁻¹ * ∫ y in a..b, p.eval y ^ 2) := hN
    _ = _ := by simp only [s]; field_simp

/-- **Theorem 20.3.1** (Hansen, p. 718; Newey 1997, Theorem 4): if `X` has compact support
`[a, b]` with density bounded below, `μ ≥ c · Lebesgue` on `[a, b]` with `c > 0`, then for the
polynomial (power) basis `ζ_K(x) ≤ K/√(c(b − a))` for all `x ∈ [a, b]`, i.e. `ζ_K = O(K)`.
(Proof: Nikolskii's inequality, the Christoffel characterisation and
`β′Q_Kβ = E[(X_K′β)²] ≥ c ∫_a^b (X_K′β)²`.) -/
theorem theorem_20_3_poly {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ} (hab : a < b)
    {c : NNReal} (hc : 0 < c) (hsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc a b)
    (hdens : c • volume.restrict (Set.Icc a b) ≤ μ) (K : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    zeta μ (powerBasis K) x ≤ K / √(c * (b - a)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hc' : (0 : ℝ) < c := hc
  have hcb : 0 < (c : ℝ) * (b - a) := mul_pos hc' hba
  have hb : ∀ i, MemLp (fun y => powerBasis K y i) 2 μ := fun i =>
    regb_memLp_of_continuous hsupp (by unfold powerBasis; fun_prop)
  set Q := qXX μ (powerBasis K) with hQdef
  set z := zetaSq μ (powerBasis K) x with hz
  have hz0 : 0 ≤ z := regb_zetaSq_nonneg hb x
  have hbound : z ≤ (K : ℝ) ^ 2 / (c * (b - a)) := by
    by_cases hQ : IsUnit Q.det
    · set β := Q⁻¹ *ᵥ powerBasis K x
      have hzβ : powerBasis K x ⬝ᵥ β = z := rfl
      have hβQ : β ⬝ᵥ (Q *ᵥ β) = z := by
        rw [mulVec_mulVec, mul_nonsing_inv Q hQ, one_mulVec, dotProduct_comm]
        exact hzβ
      have hquad := qXX_quad hb β
      rw [← hQdef, hβQ] at hquad
      have hN := regb_nikolskii_Icc hab β hx
      rw [hzβ] at hN
      have hint : (c : ℝ) * ∫ y in a..b, (powerBasis K y ⬝ᵥ β) ^ 2 ≤ z := by
        rw [hquad, intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
        have h := integral_mono_measure hdens
          (Filter.Eventually.of_forall fun y => sq_nonneg (powerBasis K y ⬝ᵥ β))
          (lp_memLp_dot hb β).integrable_sq
        rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at h
        exact h
      have hI : ∫ y in a..b, (powerBasis K y ⬝ᵥ β) ^ 2 ≤ z / c := by
        rw [le_div_iff₀ hc']; linarith
      have h2 : z ^ 2 ≤ (K : ℝ) ^ 2 / (b - a) * (z / c) :=
        hN.trans (mul_le_mul_of_nonneg_left hI (by positivity))
      rcases hz0.eq_or_lt with h0 | hpos
      · rw [← h0]; positivity
      · have : z * z ≤ z * ((K : ℝ) ^ 2 / (c * (b - a))) := by
          calc z * z = z ^ 2 := (sq z).symm
            _ ≤ (K : ℝ) ^ 2 / (b - a) * (z / c) := h2
            _ = z * ((K : ℝ) ^ 2 / (c * (b - a))) := by field_simp
        exact le_of_mul_le_mul_left this hpos
    · have : z = 0 := by
        rw [hz, zetaSq, ← hQdef, nonsing_inv_apply_not_isUnit Q hQ, zero_mulVec, dotProduct_zero]
      rw [this]; positivity
  rw [zeta, ← hz]
  calc √z ≤ √((K : ℝ) ^ 2 / (c * (b - a))) := Real.sqrt_le_sqrt hbound
    _ = K / √(c * (b - a)) := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg K)]

/-- **Theorem 20.3.1** (Hansen, p. 718), supremum form: under the hypotheses of
`theorem_20_3_poly`, `ζ_K = sup_{x ∈ [a, b]} ζ_K(x) ≤ K/√(c(b − a))`. -/
theorem theorem_20_3_poly_sup {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ} (hab : a < b)
    {c : NNReal} (hc : 0 < c) (hsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc a b)
    (hdens : c • volume.restrict (Set.Icc a b) ≤ μ) (K : ℕ) :
    zetaSup μ (powerBasis K) (Set.Icc a b) ≤ K / √(c * (b - a)) := by
  refine csSup_le ((Set.nonempty_Icc.mpr hab.le).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact theorem_20_3_poly hab hc hsupp hdens K hx

/-- Hansen, Theorem 20.3.1, p. 718 (the hypotheses are satisfiable): `X ∼ U[−1, 1]` has density
`1/2` on `[−1, 1]`, and the bound gives `ζ_K(x) ≤ K`, matching `regb_zetaSup_powerBasis_uniform`
(so the rate `O(K)` cannot be improved). -/
theorem regb_theorem_20_3_poly_uniform (K : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    zeta regb_uniform (powerBasis K) x ≤ K := by
  have : IsProbabilityMeasure regb_uniform := regb_uniform_isProbabilityMeasure
  have h := theorem_20_3_poly (μ := regb_uniform) (c := 1 / 2) (by norm_num) (by norm_num)
    regb_uniform_ae_mem le_rfl K hx
  norm_num at h
  exact h

end Hansen.SeriesRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Series least squares: reparametrisation, equivalent kernel, leave-one-out, CV

Hansen, *Econometrics* (2022), (20.5)–(20.6) (p. 708), §20.4 (p. 710), §20.7 (pp. 713–714),
§§20.16–20.17 (p. 725), §20.18 (pp. 726–727).

For a sample `x₁, …, xₙ` and a basis `X_K`, the design matrix has rows `X_K(xᵢ)′`
(`seriesDesign`); the least squares coefficient (20.5) is Hayashi's `olsCoef` and the series
estimator (20.6) is `m̂_K(x) = X_K(x)′β̂_K` (`seriesEst`).

* §20.4: replacing `X_K` by `X*_K = A_K X_K` with `A_K` nonsingular (orthogonal polynomials,
  rescaling) leaves `m̂_K` unchanged (`sls_seriesEst_reparam`, from Hayashi
  `alg_ols_mul_right`); the fitted residuals and leverages are unchanged too
  (`sls_resid_reparam`, `sls_leverage_reparam`, from F1 `idem_projMat_mul_right`).
* §20.7: `m̂_K(x) = n⁻¹ Σᵢ ŵ_K(x, Xᵢ)Yᵢ` with `ŵ_K(x, u) = X_K(x)′Q̂_K⁻¹X_K(u)`,
  `Q̂_K = n⁻¹X′X` (`sls_equivalent_kernel`).
* (20.29): `ẽ_{Ki} = ê_{Ki}(1 − X_{Ki}′(X′X)⁻¹X_{Ki})⁻¹` (`eq_20_29`, Hansen Ch 3
  `theorem_3_7`); (20.30): `CV(K) = Σ ẽ² = Σ ê²(1 − hᵢᵢ)⁻²` (`eq_20_30`).
* §20.18: under homoskedasticity the conditional variance of `m̂_K(x)` is
  `n⁻²Σ ŵ(x, Xᵢ)²σ² = n⁻¹ŵ(x, x)σ²` (`sls_homoskedastic_variance`).
-/

open Matrix Hayashi.FiniteSampleOLS

namespace Hansen.SeriesRegression

variable {S : Type*} {n K : ℕ}

/-- Hansen, (20.5), p. 708: the design matrix with rows `X_K(xᵢ)′`. -/
def seriesDesign (b : S → Fin K → ℝ) (xs : Fin n → S) : Matrix (Fin n) (Fin K) ℝ :=
  fun i => b (xs i)

/-- Hansen, (20.6), p. 708: the series estimator `m̂_K(x) = X_K(x)′β̂_K`,
`β̂_K = (X′X)⁻¹X′Y`. -/
noncomputable def seriesEst (b : S → Fin K → ℝ) (xs : Fin n → S) (y : Fin n → ℝ) (x : S) : ℝ :=
  b x ⬝ᵥ olsCoef (seriesDesign b xs) y

/-- The design matrix of the transformed basis `A X_K` is `X Aᵀ`. -/
theorem sls_design_reparam (A : Matrix (Fin K) (Fin K) ℝ) (b : S → Fin K → ℝ)
    (xs : Fin n → S) : seriesDesign (fun x => A *ᵥ b x) xs = seriesDesign b xs * Aᵀ := by
  ext i j
  simp [seriesDesign, mulVec, mul_apply, dotProduct, mul_comm]

/-- Hansen, §20.4, p. 710: orthogonalised regressors `X*_K = A_K X_K` (`A_K` nonsingular)
produce identical regression estimators (20.6). -/
theorem sls_seriesEst_reparam (A : Matrix (Fin K) (Fin K) ℝ) (hA : A.det ≠ 0)
    (b : S → Fin K → ℝ) (xs : Fin n → S) (hX : ((seriesDesign b xs)ᵀ * seriesDesign b xs).det ≠ 0)
    (y : Fin n → ℝ) (x : S) :
    seriesEst (fun x => A *ᵥ b x) xs y x = seriesEst b xs y x := by
  have hAt : Aᵀ.det ≠ 0 := by rwa [det_transpose]
  unfold seriesEst
  rw [sls_design_reparam, (alg_ols_mul_right _ hX Aᵀ hAt y).1, dotProduct_mulVec]
  have hu : IsUnit Aᵀ.det := isUnit_iff_ne_zero.mpr hAt
  have : vecMul (A *ᵥ b x) Aᵀ⁻¹ = b x := by
    rw [← vecMul_transpose, vecMul_vecMul, mul_nonsing_inv _ hu, vecMul_one]
  simp only [this]

/-- Hansen, §20.4, p. 710: the fitted residuals are invariant to `X*_K = A_K X_K`. -/
theorem sls_resid_reparam (A : Matrix (Fin K) (Fin K) ℝ) (hA : A.det ≠ 0)
    (b : S → Fin K → ℝ) (xs : Fin n → S) (hX : ((seriesDesign b xs)ᵀ * seriesDesign b xs).det ≠ 0)
    (y : Fin n → ℝ) :
    olsResid (seriesDesign (fun x => A *ᵥ b x) xs) y = olsResid (seriesDesign b xs) y := by
  have hAt : Aᵀ.det ≠ 0 := by rwa [det_transpose]
  rw [sls_design_reparam]
  exact (alg_ols_mul_right _ hX Aᵀ hAt y).2

/-- Hansen, §20.4, p. 710: the leverages `hᵢᵢ` are invariant to `X*_K = A_K X_K`. -/
theorem sls_leverage_reparam (A : Matrix (Fin K) (Fin K) ℝ) (hA : A.det ≠ 0)
    (b : S → Fin K → ℝ) (xs : Fin n → S) (i : Fin n) :
    leverage (seriesDesign (fun x => A *ᵥ b x) xs) i = leverage (seriesDesign b xs) i := by
  have hAt : Aᵀ.det ≠ 0 := by rwa [det_transpose]
  rw [eq_1_2_20, eq_1_2_20, sls_design_reparam,
    Econometrics.MatrixAlgebra.idem_projMat_mul_right _ _ hAt]

/-- Hansen, §20.7, p. 714: the sample design matrix `Q̂_K = n⁻¹X′X`. -/
noncomputable def qHatK (b : S → Fin K → ℝ) (xs : Fin n → S) : Matrix (Fin K) (Fin K) ℝ :=
  (n : ℝ)⁻¹ • ((seriesDesign b xs)ᵀ * seriesDesign b xs)

/-- Hansen, §20.7, p. 714: the weight function `ŵ_K(x, u) = X_K(x)′Q̂_K⁻¹X_K(u)`. -/
noncomputable def wHatK (b : S → Fin K → ℝ) (xs : Fin n → S) (x u : S) : ℝ :=
  b x ⬝ᵥ ((qHatK b xs)⁻¹ *ᵥ b u)

/-- Hansen, §20.7, p. 714: the series estimator is a weighted average,
`m̂_K(x) = n⁻¹ Σᵢ ŵ_K(x, Xᵢ)Yᵢ`. -/
theorem sls_equivalent_kernel (hn : 0 < n) (b : S → Fin K → ℝ) (xs : Fin n → S)
    (hX : ((seriesDesign b xs)ᵀ * seriesDesign b xs).det ≠ 0) (y : Fin n → ℝ) (x : S) :
    seriesEst b xs y x = (n : ℝ)⁻¹ * ∑ i, wHatK b xs x (xs i) * y i := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hinv : (qHatK b xs)⁻¹ = (n : ℝ) • ((seriesDesign b xs)ᵀ * seriesDesign b xs)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [qHatK, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hn', one_smul,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX)]
  have hXy : (seriesDesign b xs)ᵀ *ᵥ y = ∑ i, y i • b (xs i) := by
    ext j
    simp [mulVec, dotProduct, seriesDesign, Finset.sum_apply, mul_comm]
  unfold seriesEst wHatK olsCoef
  rw [hinv, hXy, Matrix.mulVec_sum, dotProduct_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mulVec_smul, dotProduct_smul, smul_mulVec, smul_eq_mul]
  field_simp

/-- Hansen, (20.29), p. 725: the leave-one-out prediction error
`ẽ_{Ki} = ê_{Ki}(1 − X_{Ki}′(X′X)⁻¹X_{Ki})⁻¹` (corollary of Hansen Ch 3 `theorem_3_7`). -/
theorem eq_20_29 (b : S → Fin K → ℝ) (xs : Fin n → S)
    (hX : ((seriesDesign b xs)ᵀ * seriesDesign b xs).det ≠ 0) (y : Fin n → ℝ) (i : Fin n)
    (hi : leverage (seriesDesign b xs) i < 1) :
    Hansen.LeastSquaresAlgebra.looResid (seriesDesign b xs) y i =
      (1 - leverage (seriesDesign b xs) i)⁻¹ * olsResid (seriesDesign b xs) y i :=
  (Hansen.LeastSquaresAlgebra.theorem_3_7 _ hX y i hi).2

/-- Hansen, (20.30), p. 725: the cross-validation criterion `CV(K) = Σᵢ ẽ_{Ki}²`. -/
noncomputable def cvK (b : S → Fin K → ℝ) (xs : Fin n → S) (y : Fin n → ℝ) : ℝ :=
  ∑ i, Hansen.LeastSquaresAlgebra.looResid (seriesDesign b xs) y i ^ 2

/-- Hansen, (20.30), p. 725: `CV(K) = Σᵢ ê_{Ki}²(1 − hᵢᵢ)⁻²`. -/
theorem eq_20_30 (b : S → Fin K → ℝ) (xs : Fin n → S)
    (hX : ((seriesDesign b xs)ᵀ * seriesDesign b xs).det ≠ 0) (y : Fin n → ℝ)
    (hi : ∀ i, leverage (seriesDesign b xs) i < 1) :
    cvK b xs y = ∑ i, olsResid (seriesDesign b xs) y i ^ 2 *
      ((1 - leverage (seriesDesign b xs) i)⁻¹) ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eq_20_29 b xs hX y i (hi i)]
  ring

/-- Hansen, §20.18, p. 726: under conditional homoskedasticity `σ²(Xᵢ) = σ²` the conditional
variance `n⁻² Σᵢ ŵ_K(x, Xᵢ)²σ²` of `m̂_K(x)` equals `n⁻¹ ŵ_K(x, x)σ²`. -/
theorem sls_homoskedastic_variance (hn : 0 < n) (b : S → Fin K → ℝ) (xs : Fin n → S)
    (hQ : (qHatK b xs).det ≠ 0) (x : S) (σ2 : ℝ) :
    ((n : ℝ) ^ 2)⁻¹ * ∑ i, wHatK b xs x (xs i) ^ 2 * σ2 =
      (n : ℝ)⁻¹ * wHatK b xs x x * σ2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set Q := qHatK b xs
  set v := Q⁻¹ *ᵥ b x
  have hsym : Q⁻¹ᵀ = Q⁻¹ := by
    have : Qᵀ = Q := by
      simp [Q, qHatK, transpose_smul, transpose_mul, transpose_transpose]
    rw [transpose_nonsing_inv, this]
  have hw : ∀ u, wHatK b xs x u = b u ⬝ᵥ v := by
    intro u
    simp only [wHatK, v]
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]
  have hsum : ∑ i, (b (xs i) ⬝ᵥ v) ^ 2 = (n : ℝ) * (v ⬝ᵥ (Q *ᵥ v)) := by
    simp only [Q, qHatK, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hn', one_mul]
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp only [dotProduct, mulVec, seriesDesign, sq]
  have hQv : Q *ᵥ v = b x := by
    simp only [v, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQ), one_mulVec]
  simp only [hw]
  rw [← Finset.sum_mul, hsum, hQv, dotProduct_comm]
  field_simp

end Hansen.SeriesRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Matrix convergence (§20.10)

Hansen, *Econometrics* (2022), §20.10, pp. 719–720, and the proofs of Theorems 20.4–20.5 in
§20.31, p. 738.

Setting: a random sample `Xᵢ` (Foundations' `RandomSample`) in a measurable space `S` with law
`μ = P.map (X 0)`, a family of measurable bases `b K : S → ℝ^K` with `Q_K = E[X_KX_K′]`
(Chapter 2's `qXX μ (b K)`) positive definite, and `K = Kₙ`. The sample design matrix
`Q̂_K = n⁻¹∑ᵢX_{Ki}X_{Ki}′` is `asy_qHat` (`asy_sampleGram` of the regressors), `Q_K^{−1/2}` is
the symmetric square root of `Q_K⁻¹` (`asy_qInvSqrt`, Foundations' `psdSqrt`), and the
standardized design (20.18) is `asy_qTilde = Q_K^{−1/2}Q̂_KQ_K^{−1/2}`, equal to the sample second
moment of `X̃_{Ki} = Q_K^{−1/2}X_{Ki}` (`asy_qTilde_eq`), with `X̃_K′X̃_K = ζ_K(X)²`
(`asy_qInvSqrt_dot`). Norms are Foundations' spectral norm `snorm` and Frobenius norm `fnorm`.

Proved:
* the finite-sample core of the proof of Theorem 20.4: for i.i.d. `Zᵢ` with `E[ZZ′] = I_K` and
  `Z′Z ≤ ζ²`, `E‖n⁻¹∑ZᵢZᵢ′ − I_K‖_F² ≤ ζ²K/n` (`asy_frobenius_bound`, via the variance of an
  i.i.d. mean `asy_sampleMean_sq`; for `Q̃_K`, `asy_qTilde_frobenius`);
* **Theorem 20.4** (`theorem_20_4`): `‖Q̃_K − I_K‖ →p 0` when `ζ_{Kₙ}²Kₙ/n → 0` (Markov,
  `asy_tendstoInMeasure_of_moment`);
* the deterministic lemma behind Theorem 20.5 (`asy_inv_bound`): `‖A − I‖ ≤ d < 1` implies `A` is
  nonsingular, `‖A⁻¹y‖ ≤ ‖y‖/(1 − d)` and `‖A⁻¹ − I‖ ≤ d/(1 − d)`; eigenvalue bounds
  `|λⱼ(A) − 1| ≤ ‖A − I‖` for symmetric `A` (`asy_abs_eigenvalue_sub_one_le`,
  `asy_lambda_sub_one_le`), and `λ_max(A⁻¹) = 1/λ_min(A)` for `A > 0` (`asy_lambdaMax_inv`);
* **Theorem 20.5** (`theorem_20_5`, (20.20); `theorem_20_5_lambda`, (20.21)) from the hypothesis
  `‖Q̃_K − I_K‖ →p 0`, and the corollary `asy_theorem_20_5_of_rate` discharging it;
* **Assumption 20.1** (`asy_Assumption201`) with an instance (`asy_assumption201_legendre`:
  orthonormal Legendre basis, `X ∼ U[−1, 1]`, `K = ⌊n^{1/4}⌋`);
* non-vacuity of Theorems 20.4–20.5 (`asy_theorem_20_4_uniform`): `Xᵢ` i.i.d. `U[−1, 1]`, the
  power basis (`Q_K > 0`, `asy_qXX_powerBasis_uniform_posDef`), `ζ_K = K`, `K = ⌊n^{1/4}⌋`
  (`asy_Kn_rate`: `K³/n ≤ n^{−1/4} → 0`).

Departures: Theorem 20.4 is proved under the book's own stronger proof condition `ζ_K²K/n → 0`
(§20.31); the statement under Assumption 20.1.2 (`ζ_K² log K/n → 0`, Belloni, Chernozhukov,
Chetverikov and Kato (2015), Lemma 6.2, a matrix Bernstein/Rudelson inequality) is not
formalised. Theorem 20.5 is stated with the conclusion of Theorem 20.4 as hypothesis. In (20.21)
both `λ_max(Q̃_K⁻¹)` and `1/λ_min(Q̃_K)` converge to `1` (they agree when `Q̃_K > 0`), for
`K ≥ 1` eventually (for `K = 0` the empty minimum is `0`). Assumption 20.1.1 is required for
`K ≥ 1`. Indices are shifted: the observations are `X 0, …, X (n − 1)`.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace Hansen.SeriesRegression

open Hansen.ConditionalExpectation Econometrics.MatrixAlgebra Econometrics.Asymptotics
  Econometrics.Inequalities

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Hansen, §20.10, p. 719: the sample second-moment matrix `n⁻¹ ∑_{i ≤ n} ZᵢZᵢ′` of the first
`n` observations `Z 0, …, Z (n − 1)` (the design matrix `Q̂_K` for `Zᵢ = X_K(Xᵢ)`, and `Q̃_K` for
the standardized regressors). -/
noncomputable def asy_sampleGram {k : Type*} [Fintype k] (Z : ℕ → Ω → k → ℝ) (n : ℕ) (ω : Ω) :
    Matrix k k ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, vecMulVec (Z i ω) (Z i ω)

/-- Hansen, Theorem 20.4, p. 738 (proof step): for a random sample `Wᵢ` with `E[W²] < ∞`,
`E[(n⁻¹∑ᵢWᵢ − E[W])²] = var[W]/n ≤ E[W²]/n` (variance of a sum of independent terms). -/
theorem asy_sampleMean_sq [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ} (hW : RandomSample P W)
    (h2 : MemLp (W 0) 2 P) {n : ℕ} (hn : 0 < n) :
    Integrable (fun ω => ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W i ω - ∫ ω', W 0 ω' ∂P) ^ 2) P ∧
      ∫ ω, ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W i ω - ∫ ω', W 0 ω' ∂P) ^ 2 ∂P ≤
        (n : ℝ)⁻¹ * ∫ ω, W 0 ω ^ 2 ∂P := by
  have hWi : ∀ i, MemLp (W i) 2 P := fun i => (hW.identDistrib i).symm.memLp_snd h2
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set M : Ω → ℝ := fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W i ω with hM
  have eM : M = fun ω => (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, W i) ω := by
    funext ω
    simp only [hM, Finset.sum_apply]
  have hMm : MemLp M 2 P := by
    rw [eM]
    exact (memLp_finsetSum' _ fun i _ => hWi i).const_mul _
  have hEM : ∫ ω, M ω ∂P = ∫ ω, W 0 ω ∂P := by
    rw [hM, integral_const_mul, integral_finsetSum _ fun i _ => (hWi i).integrable one_le_two]
    simp only [fun i => (hW.identDistrib i).integral_eq]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hvar : variance M P = (n : ℝ)⁻¹ * variance (W 0) P := by
    rw [eM, variance_const_mul, IndepFun.variance_sum (fun i _ => hWi i)
      (fun i _ j _ hij => hW.indep.indepFun hij)]
    simp only [fun i => (hW.identDistrib i).variance_eq]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  refine ⟨(hMm.sub (memLp_const _)).integrable_sq, ?_⟩
  change ∫ ω, (M ω - ∫ ω', W 0 ω' ∂P) ^ 2 ∂P ≤ _
  rw [← hEM, ← variance_eq_integral hMm.aemeasurable, hvar]
  exact mul_le_mul_of_nonneg_left (variance_le_expectation_sq h2.aestronglyMeasurable)
    (by positivity)

omit [MeasurableSpace Ω] in
/-- Hansen, §A.23, p. 977: `‖A‖_F² = ∑ⱼ∑ₗ aⱼₗ²`. -/
theorem asy_fnorm_sq {k : Type*} [Fintype k] (A : Matrix k k ℝ) :
    fnorm A ^ 2 = ∑ j, ∑ l, A j l ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Hansen, Theorem 20.4, p. 738 (proof step; the finite-sample core of the proof): if
`Z₁, …, Zₙ ∈ ℝ^K` is a random sample with `E[ZZ′] = I_K` and `Z′Z ≤ ζ²` almost surely, then
`E‖n⁻¹∑ᵢZᵢZᵢ′ − I_K‖_F² ≤ ζ²K/n`. -/
theorem asy_frobenius_bound [IsProbabilityMeasure P] {k : Type*} [Fintype k] [DecidableEq k]
    {Z : ℕ → Ω → k → ℝ} (hZ : RandomSample P Z)
    (hI : ∀ j l, ∫ ω, Z 0 ω j * Z 0 ω l ∂P = (1 : Matrix k k ℝ) j l) {ζ : ℝ}
    (hζ : ∀ᵐ ω ∂P, Z 0 ω ⬝ᵥ Z 0 ω ≤ ζ ^ 2) {n : ℕ} (hn : 0 < n) :
    Integrable (fun ω => fnorm (asy_sampleGram Z n ω - 1) ^ 2) P ∧
      ∫ ω, fnorm (asy_sampleGram Z n ω - 1) ^ 2 ∂P ≤ ζ ^ 2 * Fintype.card k / n := by
  have hmeas : ∀ j l, Measurable fun z : k → ℝ => z j * z l := fun j l =>
    (measurable_pi_apply j).mul (measurable_pi_apply l)
  have hW : ∀ j l, RandomSample P (fun i ω => Z i ω j * Z i ω l) := fun j l =>
    hZ.comp (hmeas j l)
  have hcoord : ∀ j, ∀ᵐ ω ∂P, Z 0 ω j ^ 2 ≤ ζ ^ 2 := fun j => hζ.mono fun ω hω => by
    refine le_trans ?_ hω
    rw [dotProduct, sq]
    exact Finset.single_le_sum (f := fun i => Z 0 ω i * Z 0 ω i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
  have hbdd : ∀ j l, ∀ᵐ ω ∂P, ‖Z 0 ω j * Z 0 ω l‖ ≤ ζ ^ 2 := fun j l => by
    filter_upwards [hcoord j, hcoord l] with ω hj hl
    rw [Real.norm_eq_abs, abs_mul, ← sq_le_sq₀ (by positivity) (sq_nonneg ζ), mul_pow, sq_abs,
      sq_abs]
    nlinarith [sq_nonneg (Z 0 ω j), sq_nonneg (Z 0 ω l), sq_nonneg ζ]
  have h2 : ∀ j l, MemLp (fun ω => Z 0 ω j * Z 0 ω l) 2 P := fun j l =>
    MemLp.of_bound ((hmeas j l).comp (hZ.measurable 0)).aestronglyMeasurable _ (hbdd j l)
  have hcore := fun j l => asy_sampleMean_sq (hW j l) (h2 j l) hn
  have hentry : ∀ ω j l, (asy_sampleGram Z n ω - 1) j l =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω j * Z i ω l -
        ∫ ω', Z 0 ω' j * Z 0 ω' l ∂P := by
    intro ω j l
    rw [hI]
    simp [asy_sampleGram, Matrix.sum_apply, vecMulVec_apply]
  have hF : (fun ω => fnorm (asy_sampleGram Z n ω - 1) ^ 2) = fun ω => ∑ j, ∑ l,
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω j * Z i ω l -
        ∫ ω', Z 0 ω' j * Z 0 ω' l ∂P) ^ 2 := by
    funext ω
    rw [asy_fnorm_sq]
    simp only [hentry]
  have hint : Integrable (fun ω => fnorm (asy_sampleGram Z n ω - 1) ^ 2) P := by
    rw [hF]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (hcore j l).1
  refine ⟨hint, ?_⟩
  rw [hF, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (hcore j l).1]
  simp only [fun j => integral_finsetSum _ fun l (_ : l ∈ Finset.univ) => (hcore j l).1]
  -- the variance bound, then `∑ⱼₗ E[Zⱼ²Zₗ²] = E[(Z′Z)²] ≤ ζ²E[Z′Z] = ζ²K`
  have hsq : ∀ j l, Integrable (fun ω => (Z 0 ω j * Z 0 ω l) ^ 2) P :=
    fun j l => (h2 j l).integrable_sq
  have hZZ : Integrable (fun ω => Z 0 ω ⬝ᵥ Z 0 ω) P := by
    simp only [dotProduct]
    exact integrable_finsetSum _ fun j _ => (h2 j j).integrable one_le_two
  calc ∑ j, ∑ l, ∫ ω, ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω j * Z i ω l -
        ∫ ω', Z 0 ω' j * Z 0 ω' l ∂P) ^ 2 ∂P
      ≤ ∑ j, ∑ l, (n : ℝ)⁻¹ * ∫ ω, (Z 0 ω j * Z 0 ω l) ^ 2 ∂P :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => (hcore j l).2
    _ = (n : ℝ)⁻¹ * ∫ ω, (Z 0 ω ⬝ᵥ Z 0 ω) ^ 2 ∂P := by
        have e : (fun ω => (Z 0 ω ⬝ᵥ Z 0 ω) ^ 2) =
            fun ω => ∑ j, ∑ l, (Z 0 ω j * Z 0 ω l) ^ 2 := by
          funext ω
          simp only [dotProduct, sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
        rw [e, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hsq j l,
          Finset.mul_sum]
        simp only [fun j => integral_finsetSum _ fun l (_ : l ∈ Finset.univ) => hsq j l,
          Finset.mul_sum]
    _ ≤ (n : ℝ)⁻¹ * ∫ ω, ζ ^ 2 * (Z 0 ω ⬝ᵥ Z 0 ω) ∂P := by
        refine mul_le_mul_of_nonneg_left (integral_mono_ae ?_ (hZZ.const_mul _) ?_)
          (by positivity)
        · refine (MemLp.of_bound (hZZ.aestronglyMeasurable.pow 2) (ζ ^ 2 * ζ ^ 2)
            ?_).integrable one_le_two
          filter_upwards [hζ] with ω hω
          have h0 : 0 ≤ Z 0 ω ⬝ᵥ Z 0 ω :=
            Finset.sum_nonneg fun i _ => mul_self_nonneg _
          rw [Real.norm_eq_abs, Pi.pow_apply, abs_of_nonneg (sq_nonneg _), sq]
          exact mul_le_mul hω hω h0 (sq_nonneg _)
        · filter_upwards [hζ] with ω hω
          have h0 : 0 ≤ Z 0 ω ⬝ᵥ Z 0 ω :=
            Finset.sum_nonneg fun i _ => mul_self_nonneg _
          rw [sq (Z 0 ω ⬝ᵥ Z 0 ω)]
          exact mul_le_mul_of_nonneg_right hω h0
    _ = ζ ^ 2 * Fintype.card k / n := by
        rw [integral_const_mul]
        simp only [dotProduct]
        rw [integral_finsetSum _ fun j _ => (h2 j j).integrable one_le_two]
        simp only [hI, one_apply_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        ring

/-- Hansen, Theorem 20.4, p. 738 (proof step; Markov's inequality, (B.36)): if `|Tₙ|ᵖ ≤ Vₙ` with
`E[Vₙ] ≤ cₙ → 0`, then `Tₙ →p 0`. -/
theorem asy_tendstoInMeasure_of_moment [IsProbabilityMeasure P] {T V : ℕ → Ω → ℝ} {c : ℕ → ℝ}
    {p : ℕ} (hle : ∀ n ω, |T n ω| ^ p ≤ V n ω) (hint : ∀ᶠ n in atTop, Integrable (V n) P)
    (hc : ∀ᶠ n in atTop, ∫ ω, V n ω ∂P ≤ c n) (hc0 : Tendsto c atTop (𝓝 0)) :
    TendstoInMeasure P T atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hεp : 0 < ε ^ p := pow_pos hε p
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_
    (by simpa using hc0.div_const (ε ^ p))
  filter_upwards [hint, hc] with n hn hcn
  have hV0 : 0 ≤ᵐ[P] V n :=
    Eventually.of_forall fun ω => (pow_nonneg (abs_nonneg _) p).trans (hle n ω)
  have hm := mul_meas_ge_le_integral_of_nonneg hV0 hn (ε ^ p)
  have hsub : P.real {ω | ε ≤ ‖T n ω - (0 : Ω → ℝ) ω‖} ≤ P.real {ω | ε ^ p ≤ V n ω} := by
    refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
    have h1 : ε ≤ |T n ω| := by simpa using hω
    exact (pow_le_pow_left₀ hε.le h1 p).trans (hle n ω)
  rw [le_div_iff₀ hεp]
  calc P.real {ω | ε ≤ ‖T n ω - (0 : Ω → ℝ) ω‖} * ε ^ p ≤ ε ^ p * P.real {ω | ε ^ p ≤ V n ω} := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsub hεp.le
    _ ≤ c n := hm.trans hcn

variable {S : Type*} [MeasurableSpace S] {k : Type*} [Fintype k] [DecidableEq k]

omit [Fintype k] [DecidableEq k] in
/-- Hansen, (20.18), p. 719 (proof step): `Q_K⁻¹` is symmetric. -/
theorem asy_qXX_inv_isHermitian [Fintype k] [DecidableEq k] (μ : Measure S) (b : S → k → ℝ) :
    (qXX μ b)⁻¹.IsHermitian := by
  rw [loewner_isHermitian_iff, transpose_nonsing_inv, qXX_transpose]

/-- Hansen, (20.18), p. 719: `Q_K^{−1/2}`, the symmetric square root of `Q_K⁻¹`. -/
noncomputable def asy_qInvSqrt (μ : Measure S) (b : S → k → ℝ) : Matrix k k ℝ :=
  psdSqrt (asy_qXX_inv_isHermitian μ b)

omit [DecidableEq k] in
/-- Hansen, §20.10, p. 719: the sample design matrix `Q̂_K = n⁻¹∑ᵢ X_K(Xᵢ)X_K(Xᵢ)′`. -/
noncomputable def asy_qHat (b : S → k → ℝ) (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) : Matrix k k ℝ :=
  asy_sampleGram (fun i ω => b (X i ω)) n ω

/-- Hansen, (20.18), p. 719: the standardized design matrix `Q̃_K = Q_K^{−1/2}Q̂_KQ_K^{−1/2}`. -/
noncomputable def asy_qTilde (μ : Measure S) (b : S → k → ℝ) (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) :
    Matrix k k ℝ :=
  asy_qInvSqrt μ b * asy_qHat b X n ω * asy_qInvSqrt μ b

/-- Hansen, (20.18), p. 719 (proof step): for `Q_K > 0`, `S = Q_K^{−1/2}` is symmetric,
`SS = Q_K⁻¹`, `SQ_KS = I_K`, and `S` is nonsingular. -/
theorem asy_qInvSqrt_props {μ : Measure S} {b : S → k → ℝ} (hQ : (qXX μ b).PosDef) :
    (asy_qInvSqrt μ b)ᵀ = asy_qInvSqrt μ b ∧ asy_qInvSqrt μ b * asy_qInvSqrt μ b = (qXX μ b)⁻¹ ∧
      asy_qInvSqrt μ b * qXX μ b * asy_qInvSqrt μ b = 1 ∧ IsUnit (asy_qInvSqrt μ b).det := by
  set Q := qXX μ b with hQdef
  set R := asy_qInvSqrt μ b with hR
  have hRt : Rᵀ = R := loewner_sqrt_transpose _
  have hRR : R * R = Q⁻¹ := loewner_sqrt_mul_self hQ.inv.posSemidef
  have hQu : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hRu : IsUnit R.det := by
    have h := congrArg Matrix.det hRR
    rw [det_mul] at h
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, zero_mul] at h
    exact hQ.inv.det_pos.ne h
  refine ⟨hRt, hRR, ?_, hRu⟩
  have key : R * (R * Q * R) * R = R * 1 * R := by
    calc R * (R * Q * R) * R = (R * R) * Q * (R * R) := by simp only [Matrix.mul_assoc]
      _ = R * R := by rw [hRR, nonsing_inv_mul _ hQu, Matrix.one_mul]
      _ = R * 1 * R := by rw [Matrix.mul_one]
  have hc := congrArg (fun M => R⁻¹ * M * R⁻¹) key
  simp only [← Matrix.mul_assoc, nonsing_inv_mul _ hRu, Matrix.one_mul] at hc
  simpa only [Matrix.mul_assoc, mul_nonsing_inv _ hRu, Matrix.mul_one] using hc

omit [MeasurableSpace Ω] in
/-- Hansen, (20.18), p. 719: `Q̃_K = n⁻¹∑ᵢX̃_{Ki}X̃_{Ki}′` is the sample second-moment matrix of the
standardized regressors `X̃_{Ki} = Q_K^{−1/2}X_{Ki}`. -/
theorem asy_qTilde_eq (μ : Measure S) (b : S → k → ℝ) (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) :
    asy_qTilde μ b X n ω = asy_sampleGram (fun i ω => asy_qInvSqrt μ b *ᵥ b (X i ω)) n ω := by
  have hRt : (asy_qInvSqrt μ b)ᵀ = asy_qInvSqrt μ b := loewner_sqrt_transpose _
  simp only [asy_qTilde, asy_qHat, asy_sampleGram, Matrix.mul_smul, Matrix.smul_mul,
    Finset.mul_sum, Finset.sum_mul, mul_vecMulVec, vecMulVec_mul]
  simp only [← mulVec_transpose, hRt]

/-- Hansen, (20.15) and (20.18), p. 719: `X̃_K′X̃_K = X_K′Q_K⁻¹X_K = ζ_K(X)²`. -/
theorem asy_qInvSqrt_dot {μ : Measure S} {b : S → k → ℝ} (hQ : (qXX μ b).PosDef) (x : S) :
    (asy_qInvSqrt μ b *ᵥ b x) ⬝ᵥ (asy_qInvSqrt μ b *ᵥ b x) = zetaSq μ b x := by
  obtain ⟨hRt, hRR, -, -⟩ := asy_qInvSqrt_props hQ
  rw [zetaSq, dotProduct_mulVec, ← mulVec_transpose, hRt, mulVec_mulVec, hRR, dotProduct_comm]

omit [DecidableEq k] in
/-- Measurability of `x ↦ A X_K(x)`. -/
theorem asy_measurable_mulVec {b : S → k → ℝ} (hb : Measurable b) (A : Matrix k k ℝ) :
    Measurable fun x => A *ᵥ b x :=
  measurable_pi_iff.mpr fun j => by
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun l _ => measurable_const.mul ((measurable_pi_apply l).comp hb)

/-- Hansen, Theorem 20.4, p. 738 (the bound of the proof, for one `K`): for a random sample `Xᵢ`
with `Q_K > 0` and `ζ_K(X)² ≤ ζ_K²` a.s. (20.17), `E‖Q̃_K − I_K‖_F² ≤ ζ_K²K/n`. -/
theorem asy_qTilde_frobenius [IsProbabilityMeasure P] {X : ℕ → Ω → S} (hX : RandomSample P X)
    {b : S → k → ℝ} (hbm : Measurable b) (hb2 : ∀ j, MemLp (fun x => b x j) 2 (P.map (X 0)))
    (hQ : (qXX (P.map (X 0)) b).PosDef) {ζ : ℝ}
    (hζ : ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) b (X 0 ω) ≤ ζ ^ 2) {n : ℕ} (hn : 0 < n) :
    Integrable (fun ω => fnorm (asy_qTilde (P.map (X 0)) b X n ω - 1) ^ 2) P ∧
      ∫ ω, fnorm (asy_qTilde (P.map (X 0)) b X n ω - 1) ^ 2 ∂P ≤
        ζ ^ 2 * Fintype.card k / n := by
  set μ := P.map (X 0) with hμ
  set R := asy_qInvSqrt μ b with hR
  obtain ⟨hRt, -, hRQR, -⟩ := asy_qInvSqrt_props hQ
  have hmv := asy_measurable_mulVec hbm R
  have hZ : RandomSample P (fun i ω => R *ᵥ b (X i ω)) := hX.comp hmv
  have hI : ∀ j l, ∫ ω, (R *ᵥ b (X 0 ω)) j * (R *ᵥ b (X 0 ω)) l ∂P =
      (1 : Matrix k k ℝ) j l := by
    intro j l
    have hg : Measurable fun x => (R *ᵥ b x) j * (R *ᵥ b x) l :=
      ((measurable_pi_apply j).comp hmv).mul ((measurable_pi_apply l).comp hmv)
    rw [← integral_map (f := fun x => (R *ᵥ b x) j * (R *ᵥ b x) l)
      (hX.measurable 0).aemeasurable hg.aestronglyMeasurable, ← hμ]
    change qXX μ (fun x => R *ᵥ b x) j l = _
    rw [regb_qXX_mulVec hb2 R, hRt, hRQR]
  have hζ' : ∀ᵐ ω ∂P, (R *ᵥ b (X 0 ω)) ⬝ᵥ (R *ᵥ b (X 0 ω)) ≤ ζ ^ 2 :=
    hζ.mono fun ω hω => by rw [hR, asy_qInvSqrt_dot hQ]; exact hω
  have h := asy_frobenius_bound hZ hI hζ' hn
  simp only [asy_qTilde_eq]
  exact h

/-- **Theorem 20.4** (Hansen, p. 719; proof p. 738, under the book's own stronger rate
`ζ_K²K/n → 0`): for a random sample `Xᵢ`, measurable square-integrable bases `X_K` with
`Q_K > 0`, `ζ_K(X)² ≤ ζ_K²` a.s. (20.17), and `K = Kₙ` with `ζ_{Kₙ}²Kₙ/n → 0`,
`‖Q̃_K − I_K‖ →p 0` (spectral norm, (20.19)). -/
theorem theorem_20_4 [IsProbabilityMeasure P] {X : ℕ → Ω → S} (hX : RandomSample P X)
    {b : (K : ℕ) → S → Fin K → ℝ} (hbm : ∀ K, Measurable (b K))
    (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2) {Kn : ℕ → ℕ}
    (hrate : Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 * Kn n / n) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => snorm (asy_qTilde (P.map (X 0)) (b (Kn n)) X n ω - 1))
      atTop 0 := by
  have hb := fun n (hn : 0 < n) => asy_qTilde_frobenius hX (hbm (Kn n)) (hb2 (Kn n))
    (hQ (Kn n)) (hζ (Kn n)) hn
  refine asy_tendstoInMeasure_of_moment (p := 2)
    (V := fun n ω => fnorm (asy_qTilde (P.map (X 0)) (b (Kn n)) X n ω - 1) ^ 2) ?_ ?_ ?_ hrate
  · intro n ω
    have h0 : 0 ≤ snorm (asy_qTilde (P.map (X 0)) (b (Kn n)) X n ω - 1) := by
      rcases Nat.eq_zero_or_pos (Fintype.card (Fin (Kn n))) with h | h
      · rw [norms_snorm_of_card _ (by omega)]
      · rw [norms_snorm_def _ h]; exact Real.sqrt_nonneg _
    rw [abs_of_nonneg h0]
    exact pow_le_pow_left₀ h0 (eq_A_18 _) 2
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (hb n hn).1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have := (hb n hn).2
    rwa [Fintype.card_fin] at this

omit [DecidableEq k] in
/-- `‖A‖ ≥ 0`. -/
theorem asy_snorm_nonneg [DecidableEq k] (A : Matrix k k ℝ) : 0 ≤ snorm A := by
  rcases Nat.eq_zero_or_pos (Fintype.card k) with h | h
  · rw [norms_snorm_of_card _ (by omega)]
  · rw [norms_snorm_def _ h]; exact Real.sqrt_nonneg _

omit [DecidableEq k] in
/-- `‖Ax‖ ≤ ‖A‖‖x‖`, also with no coordinates. -/
theorem asy_vnorm_mulVec_le [DecidableEq k] (A : Matrix k k ℝ) (x : k → ℝ) :
    vnorm (A *ᵥ x) ≤ snorm A * vnorm x := by
  rcases Nat.eq_zero_or_pos (Fintype.card k) with h | h
  · have : IsEmpty k := Fintype.card_eq_zero_iff.mp h
    simp [vnorm, snorm]
  · exact norms_snorm_consistent A h x

/-- Hansen, Theorem 20.5, p. 738 (proof step; deterministic): if `‖A − I‖ ≤ δ < 1` then
`‖Ax‖ ≥ (1 − δ)‖x‖`, `A` is nonsingular, `‖A⁻¹y‖ ≤ ‖y‖/(1 − δ)` and
`‖A⁻¹ − I‖ ≤ δ/(1 − δ)` (no symmetry is needed). -/
theorem asy_inv_bound {A : Matrix k k ℝ} {δ : ℝ} (hA : snorm (A - 1) ≤ δ) (hδ : δ < 1) :
    (∀ x, (1 - δ) * vnorm x ≤ vnorm (A *ᵥ x)) ∧ IsUnit A.det ∧
      (∀ y, (1 - δ) * vnorm (A⁻¹ *ᵥ y) ≤ vnorm y) ∧ snorm (A⁻¹ - 1) ≤ δ / (1 - δ) := by
  have hδ0 : 0 ≤ δ := (asy_snorm_nonneg _).trans hA
  have h1 : 0 < 1 - δ := by linarith
  have hlow : ∀ x, (1 - δ) * vnorm x ≤ vnorm (A *ᵥ x) := by
    intro x
    have e : x = A *ᵥ x + (-1 : ℝ) • ((A - 1) *ᵥ x) := by
      rw [sub_mulVec, one_mulVec]; module
    have ht := (norms_vnorm_norm_axioms (-1 : ℝ) (A *ᵥ x) ((-1 : ℝ) • ((A - 1) *ᵥ x))).2.1
    rw [← e, (norms_vnorm_norm_axioms (-1 : ℝ) ((A - 1) *ᵥ x) x).1, abs_neg, abs_one,
      one_mul] at ht
    have hB := asy_vnorm_mulVec_le (A - 1) x
    have hx0 := (norms_vnorm_sq x).2
    nlinarith
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    have h0 : A *ᵥ (x - y) = 0 := by
      change A *ᵥ x = A *ᵥ y at hxy
      rw [mulVec_sub, hxy, sub_self]
    have hl := hlow (x - y)
    rw [h0] at hl
    have hz : vnorm (0 : k → ℝ) = 0 := by simp [vnorm]
    rw [hz] at hl
    have hx0 := (norms_vnorm_sq (x - y)).2
    have hv : vnorm (x - y) = 0 := by nlinarith
    exact sub_eq_zero.mp ((norms_vnorm_norm_axioms 1 (x - y) 0).2.2 hv)
  have hu : IsUnit A.det := (isUnit_iff_isUnit_det A).mp (mulVec_injective_iff_isUnit.mp hinj)
  have hinv : ∀ y, (1 - δ) * vnorm (A⁻¹ *ᵥ y) ≤ vnorm y := by
    intro y
    have := hlow (A⁻¹ *ᵥ y)
    rwa [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec] at this
  refine ⟨hlow, hu, hinv, ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card k) with h | h
  · rw [norms_snorm_of_card _ (by omega)]; positivity
  obtain ⟨⟨x, hx, hq⟩, -⟩ := (norms_snorm_induced (A⁻¹ - 1) h).1
  have hx1 : vnorm x = 1 := by rw [vnorm, hx, Real.sqrt_one]
  have e : (A⁻¹ - 1) *ᵥ x = A⁻¹ *ᵥ ((-1 : ℝ) • ((A - 1) *ᵥ x)) := by
    rw [mulVec_smul, mulVec_mulVec, Matrix.mul_sub, nonsing_inv_mul _ hu, Matrix.mul_one,
      sub_mulVec, sub_mulVec, one_mulVec]
    module
  rw [hq, e, le_div_iff₀ h1, mul_comm]
  refine (hinv _).trans ?_
  rw [(norms_vnorm_norm_axioms (-1 : ℝ) ((A - 1) *ᵥ x) x).1, abs_neg, abs_one, one_mul]
  calc vnorm ((A - 1) *ᵥ x) ≤ snorm (A - 1) * vnorm x := asy_vnorm_mulVec_le _ x
    _ ≤ δ := by rw [hx1, mul_one]; exact hA

/-- Hansen, Theorem 20.5, p. 738 (proof step): every eigenvalue of a symmetric `A` satisfies
`|λⱼ − 1| ≤ ‖A − I‖`. -/
theorem asy_abs_eigenvalue_sub_one_le {A : Matrix k k ℝ} (hA : A.IsHermitian) (i : k) :
    |hA.eigenvalues i - 1| ≤ snorm (A - 1) := by
  have hk : 0 < Fintype.card k := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨j, rfl⟩ := (eigenIdx k).surjective i
  set v := eigenVec hA j with hv
  have hv1 : v ⬝ᵥ v = 1 := by rw [hv, eigen_eigenVec_dotProduct]; simp
  have hvn : vnorm v = 1 := by rw [vnorm, hv1, Real.sqrt_one]
  have e : hA.eigenvalues (eigenIdx k j) - 1 = v ⬝ᵥ ((A - 1) *ᵥ v) := by
    rw [(eigen_eigenvalues_eigenIdx hA j).1, ← eigen_eigenVec_quad hA j, ← hv, sub_mulVec,
      one_mulVec, dotProduct_sub, hv1]
  rw [e]
  refine (eq_B_12 _ _).trans ?_
  rw [hvn, one_mul]
  calc vnorm ((A - 1) *ᵥ v) ≤ snorm (A - 1) * vnorm v := norms_snorm_consistent _ hk v
    _ = snorm (A - 1) := by rw [hvn, mul_one]

/-- Hansen, (20.21), p. 720: the largest eigenvalue `λ_max(A) = maxⱼ λⱼ` of a symmetric matrix. -/
noncomputable def asy_lambdaMax {A : Matrix k k ℝ} (hA : A.IsHermitian) : ℝ :=
  ⨆ i, hA.eigenvalues i

/-- Hansen, Theorem 20.5, p. 738 (proof step): for symmetric `A` with at least one row,
`|λ_min(A) − 1| ≤ ‖A − I‖` and `|λ_max(A) − 1| ≤ ‖A − I‖`. -/
theorem asy_lambda_sub_one_le [Nonempty k] {A : Matrix k k ℝ} (hA : A.IsHermitian) :
    |lambdaMin hA - 1| ≤ snorm (A - 1) ∧ |asy_lambdaMax hA - 1| ≤ snorm (A - 1) := by
  have hb := asy_abs_eigenvalue_sub_one_le hA
  obtain ⟨i0⟩ := ‹Nonempty k›
  have hbb : BddBelow (Set.range hA.eigenvalues) := (Set.finite_range _).bddBelow
  have hba : BddAbove (Set.range hA.eigenvalues) := (Set.finite_range _).bddAbove
  constructor
  · rw [abs_le]
    constructor
    · have : 1 - snorm (A - 1) ≤ lambdaMin hA :=
        le_ciInf fun i => by have := abs_le.mp (hb i); linarith
      linarith
    · have h1 : lambdaMin hA ≤ hA.eigenvalues i0 := ciInf_le hbb i0
      have := abs_le.mp (hb i0); linarith
  · rw [abs_le]
    constructor
    · have h1 : hA.eigenvalues i0 ≤ asy_lambdaMax hA := le_ciSup hba i0
      have := abs_le.mp (hb i0); linarith
    · have : asy_lambdaMax hA ≤ 1 + snorm (A - 1) :=
        ciSup_le fun i => by have := abs_le.mp (hb i); linarith
      linarith

/-- Hansen, (20.21), p. 720: for `A > 0` (with at least one row),
`λ_max(A⁻¹) = 1/λ_min(A)`. -/
theorem asy_lambdaMax_inv [Nonempty k] {A : Matrix k k ℝ} (hA : A.PosDef) :
    asy_lambdaMax hA.inv.isHermitian = 1 / lambdaMin hA.isHermitian := by
  have hk : 0 < Fintype.card k := Fintype.card_pos
  have hu : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
  have hlpos : 0 < lambdaMin hA.isHermitian := hclt_lambdaMin_pos hA
  have hB := hA.inv.isHermitian
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    obtain ⟨j, rfl⟩ := (eigenIdx k).surjective i
    set w := eigenVec hB j with hw
    have hw1 : w ⬝ᵥ w = 1 := by rw [hw, eigen_eigenVec_dotProduct]; simp
    have hev := eigen_eigenVec_mulVec hB j
    rw [← hw, ← (eigen_eigenvalues_eigenIdx hB j).1] at hev
    set ν := hB.eigenvalues (eigenIdx k j) with hν
    have hνpos : 0 < ν := hA.inv.eigenvalues_pos _
    have hAw : ν • (A *ᵥ w) = w := by
      rw [← mulVec_smul, ← hev, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    have hq := hclt_lambdaMin_le hA.isHermitian w
    rw [hw1, mul_one] at hq
    have h1 : ν * (w ⬝ᵥ (A *ᵥ w)) = 1 := by
      rw [← smul_eq_mul, ← dotProduct_smul, hAw, hw1]
    rw [le_div_iff₀ hlpos]
    nlinarith
  · obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := hA.isHermitian.eigenvalues)
    obtain ⟨j, rfl⟩ := (eigenIdx k).surjective i
    set v := eigenVec hA.isHermitian j with hv
    have hv1 : v ⬝ᵥ v = 1 := by rw [hv, eigen_eigenVec_dotProduct]; simp
    have hev := eigen_eigenVec_mulVec hA.isHermitian j
    rw [← hv, ← (eigen_eigenvalues_eigenIdx hA.isHermitian j).1, hi] at hev
    change A *ᵥ v = lambdaMin hA.isHermitian • v at hev
    have hinv : A⁻¹ *ᵥ v = (lambdaMin hA.isHermitian)⁻¹ • v := by
      have := congrArg (fun y => (lambdaMin hA.isHermitian)⁻¹ • (A⁻¹ *ᵥ y)) hev
      simp only [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, mulVec_smul,
        smul_smul, inv_mul_cancel₀ hlpos.ne', one_smul] at this
      exact this.symm
    have hq := (extrema_quad_bounds hB v _ (asy_lambdaMax hB)
      (fun i => ciInf_le (Set.finite_range _).bddBelow i)
      (fun i => le_ciSup (Set.finite_range _).bddAbove i)).2
    rw [hinv, dotProduct_smul, hv1, smul_eq_mul, mul_one, mul_one] at hq
    rw [one_div]
    exact hq

omit [MeasurableSpace Ω] in
/-- Hansen, (20.18), p. 719: `Q̃_K` is symmetric. -/
theorem asy_qTilde_isHermitian (μ : Measure S) (b : S → k → ℝ) (X : ℕ → Ω → S)
    (n : ℕ) (ω : Ω) : (asy_qTilde μ b X n ω).IsHermitian := by
  rw [loewner_isHermitian_iff, asy_qTilde_eq]
  simp only [asy_sampleGram, transpose_smul, transpose_sum, transpose_vecMulVec]

omit [MeasurableSpace Ω] in
/-- Hansen, (20.21), p. 720: `Q̃_K⁻¹` is symmetric. -/
theorem asy_qTilde_inv_isHermitian (μ : Measure S) (b : S → k → ℝ)
    (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) : (asy_qTilde μ b X n ω)⁻¹.IsHermitian := by
  have h := (loewner_isHermitian_iff _).mp (asy_qTilde_isHermitian μ b X n ω)
  rw [loewner_isHermitian_iff, transpose_nonsing_inv, h]

/-- Hansen, Theorem 20.5, p. 738 (proof step; continuous mapping): if `dₙ →p 0` and `fₙ` is
within `ε` of `c` whenever `|dₙ| < η(ε)`, then `fₙ →p c`. -/
theorem asy_tendstoInMeasure_of_control {d f : ℕ → Ω → ℝ} {c : ℝ}
    (hd : TendstoInMeasure P d atTop 0)
    (hctrl : ∀ ε, 0 < ε → ∃ η, 0 < η ∧
      ∀ᶠ n in atTop, ∀ ω, |d n ω| < η → |f n ω - c| < ε) :
    TendstoInMeasure P f atTop (fun _ => c) := by
  rw [tendstoInMeasure_iff_norm] at hd ⊢
  intro ε hε
  obtain ⟨η, hη, hev⟩ := hctrl ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hd η hη)
    (Eventually.of_forall fun _ => zero_le) (hev.mono fun n h => measure_mono fun ω hω => ?_)
  have h1 : ε ≤ |f n ω - c| := by simpa using hω
  by_contra hc
  have h2 : |d n ω| < η := by simpa using hc
  exact absurd (h ω h2) (not_lt.mpr h1)

/-- Hansen, Theorem 20.5, p. 738 (proof step): `δ/(1 − δ) < ε` once `0 ≤ δ < min(1/2, ε/2)`. -/
theorem asy_small_ratio {ε : ℝ} (hε : 0 < ε) : ∃ η, 0 < η ∧ η ≤ 1 / 2 ∧
    ∀ δ, 0 ≤ δ → δ < η → δ / (1 - δ) < ε := by
  refine ⟨min (1 / 2) (ε / 4), by positivity, min_le_left _ _, fun δ h0 hδ => ?_⟩
  have h1 : δ < 1 / 2 := hδ.trans_le (min_le_left _ _)
  have h2 : δ < ε / 4 := hδ.trans_le (min_le_right _ _)
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- **Theorem 20.5** (Hansen, p. 720; proof p. 738), (20.20): if `‖Q̃_K − I_K‖ →p 0` (the
conclusion (20.19) of Theorem 20.4) then `‖Q̃_K⁻¹ − I_K‖ →p 0`. -/
theorem theorem_20_5 {μ : Measure S} {X : ℕ → Ω → S} {b : (K : ℕ) → S → Fin K → ℝ}
    {Kn : ℕ → ℕ}
    (h : TendstoInMeasure P (fun n ω => snorm (asy_qTilde μ (b (Kn n)) X n ω - 1)) atTop 0) :
    TendstoInMeasure P (fun n ω => snorm ((asy_qTilde μ (b (Kn n)) X n ω)⁻¹ - 1)) atTop 0 := by
  have h' := asy_tendstoInMeasure_of_control (c := 0)
    (f := fun n ω => snorm ((asy_qTilde μ (b (Kn n)) X n ω)⁻¹ - 1)) h ?_
  · exact h'
  intro ε hε
  obtain ⟨η, hη, hη2, hr⟩ := asy_small_ratio hε
  refine ⟨η, hη, Eventually.of_forall fun n ω hd => ?_⟩
  have h0 := asy_snorm_nonneg (asy_qTilde μ (b (Kn n)) X n ω - 1)
  rw [abs_of_nonneg h0] at hd
  have hb := (asy_inv_bound le_rfl (hd.trans_le hη2 |>.trans (by norm_num))).2.2.2
  rw [sub_zero, abs_of_nonneg (asy_snorm_nonneg _)]
  exact hb.trans_lt (hr _ h0 hd)

/-- **Theorem 20.5** (Hansen, p. 720; proof p. 738), (20.21): if `‖Q̃_K − I_K‖ →p 0` and
`K ≥ 1`, then `λ_max(Q̃_K⁻¹) →p 1` and `1/λ_min(Q̃_K) →p 1` (the two agree whenever `Q̃_K > 0`,
`asy_lambdaMax_inv`, in particular whenever `‖Q̃_K − I_K‖ < 1`). -/
theorem theorem_20_5_lambda {μ : Measure S} {X : ℕ → Ω → S} {b : (K : ℕ) → S → Fin K → ℝ}
    {Kn : ℕ → ℕ} (hK : ∀ᶠ n in atTop, 0 < Kn n)
    (h : TendstoInMeasure P (fun n ω => snorm (asy_qTilde μ (b (Kn n)) X n ω - 1)) atTop 0) :
    TendstoInMeasure P (fun n ω => asy_lambdaMax (asy_qTilde_inv_isHermitian μ (b (Kn n)) X n ω))
        atTop (fun _ => 1) ∧
      TendstoInMeasure P (fun n ω => 1 / lambdaMin (asy_qTilde_isHermitian μ (b (Kn n)) X n ω))
        atTop (fun _ => 1) := by
  constructor
  · refine asy_tendstoInMeasure_of_control (theorem_20_5 h) fun ε hε =>
      ⟨ε, hε, hK.mono fun n hn ω hd => ?_⟩
    have : Nonempty (Fin (Kn n)) := ⟨⟨0, hn⟩⟩
    have := (asy_lambda_sub_one_le (asy_qTilde_inv_isHermitian μ (b (Kn n)) X n ω)).2
    exact this.trans_lt (by rwa [abs_of_nonneg (asy_snorm_nonneg _)] at hd)
  · refine asy_tendstoInMeasure_of_control h fun ε hε => ?_
    obtain ⟨η, hη, hη2, hr⟩ := asy_small_ratio hε
    refine ⟨η, hη, hK.mono fun n hn ω hd => ?_⟩
    have : Nonempty (Fin (Kn n)) := ⟨⟨0, hn⟩⟩
    have h0 := asy_snorm_nonneg (asy_qTilde μ (b (Kn n)) X n ω - 1)
    rw [abs_of_nonneg h0] at hd
    have hl := abs_le.mp (asy_lambda_sub_one_le (asy_qTilde_isHermitian μ (b (Kn n)) X n ω)).1
    set L := lambdaMin (asy_qTilde_isHermitian μ (b (Kn n)) X n ω)
    set d := snorm (asy_qTilde μ (b (Kn n)) X n ω - 1)
    have hLpos : 0 < L := by linarith
    have hd1 : 1 - d ≤ L := by linarith
    have hratio := hr d h0 hd
    have e : 1 / L - 1 = (1 - L) / L := by field_simp
    rw [e, abs_div, abs_of_pos hLpos]
    calc |1 - L| / L ≤ d / (1 - d) := by
          apply div_le_div₀ h0 (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith) hd1
      _ < ε := hratio

/-- Hansen, Theorems 20.4–20.5, pp. 719–720: under `ζ_{Kₙ}²Kₙ/n → 0` (the hypotheses of
`theorem_20_4`), `‖Q̃_K⁻¹ − I_K‖ →p 0` (20.20). -/
theorem asy_theorem_20_5_of_rate [IsProbabilityMeasure P] {X : ℕ → Ω → S} (hX : RandomSample P X)
    {b : (K : ℕ) → S → Fin K → ℝ} (hbm : ∀ K, Measurable (b K))
    (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2) {Kn : ℕ → ℕ}
    (hrate : Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 * Kn n / n) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => snorm ((asy_qTilde (P.map (X 0)) (b (Kn n)) X n ω)⁻¹ - 1))
      atTop 0 :=
  theorem_20_5 (theorem_20_4 hX hbm hb2 hQ hζ hrate)

omit [Fintype k] [DecidableEq k] in
/-- Hansen, Assumption 20.1, p. 719 (proof step): `Q_K` is symmetric. -/
theorem asy_qXX_isHermitian (μ : Measure S) (b : S → k → ℝ) : (qXX μ b).IsHermitian := by
  rw [loewner_isHermitian_iff, qXX_transpose]

/-- **Assumption 20.1** (Hansen, p. 719): (1) `λ_min(Q_K) ≥ λ > 0` for all `K ≥ 1`;
(2) `ζ_K² log(K)/n → 0` along `K = Kₙ`. -/
def asy_Assumption201 (μ : Measure S) (b : (K : ℕ) → S → Fin K → ℝ) (ζ : ℕ → ℝ) (Kn : ℕ → ℕ) :
    Prop :=
  (∃ lam : ℝ, 0 < lam ∧ ∀ K, 0 < K → lam ≤ lambdaMin (asy_qXX_isHermitian μ (b K))) ∧
    Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 * Real.log (Kn n) / n) atTop (𝓝 0)

/-! ### A concrete instance: `X ∼ U[−1, 1]` -/

/-- Hansen, §20.9, p. 718 (example): the law of an i.i.d. `U[−1, 1]` sequence, the product
`∏ U[−1, 1]` on `ℝ^ℕ`. -/
noncomputable def asy_uniformSample : Measure (ℕ → ℝ) := by
  have : IsProbabilityMeasure regb_uniform := regb_uniform_isProbabilityMeasure
  exact Measure.infinitePi fun _ => regb_uniform

/-- Hansen, §20.10, p. 719 (example): the coordinates of `asy_uniformSample` are a random sample
from `U[−1, 1]`. -/
theorem asy_uniformSample_props :
    IsProbabilityMeasure asy_uniformSample ∧
      RandomSample asy_uniformSample (fun i ω => ω i) ∧
      asy_uniformSample.map (fun ω => ω 0) = regb_uniform := by
  have : IsProbabilityMeasure regb_uniform := regb_uniform_isProbabilityMeasure
  obtain ⟨h1, h2⟩ := randomSample_coord regb_uniform
  exact ⟨by unfold asy_uniformSample; infer_instance, h1, (h2 0).map_eq⟩

/-- Hansen, §20.2, p. 708: the power basis is measurable. -/
theorem asy_measurable_powerBasis (K : ℕ) : Measurable (powerBasis K) :=
  measurable_pi_iff.mpr fun j => by unfold powerBasis; fun_prop

/-- Hansen, Assumption 20.1.1, p. 719 (example): for `X ∼ U[−1, 1]` the power basis has
`Q_K > 0` (`Q_K = A⁻¹A⁻ᵀ` for the nonsingular Legendre matrix `A`). -/
theorem asy_qXX_powerBasis_uniform_posDef (K : ℕ) :
    (qXX regb_uniform (powerBasis K)).PosDef := by
  set A := regb_legendreONBMatrix K
  have hu : IsUnit A.det := regb_legendreONBMatrix_isUnit K
  have h1 := regb_qXX_mulVec (regb_memLp_powerBasis_uniform K) A
  have e : (fun x => A *ᵥ powerBasis K x) = regb_legendreONB K := by
    funext x; rw [regb_legendreONB_eq_mulVec]
  rw [e, regb_qXX_legendreONB] at h1
  have huT : IsUnit Aᵀ.det := by rw [det_transpose]; exact hu
  have hQ : qXX regb_uniform (powerBasis K) = A⁻¹ * 1 * A⁻¹ᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv, h1]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul,
      Matrix.mul_assoc, mul_nonsing_inv _ huT, Matrix.mul_one]
  rw [hQ]
  refine PosDef.one.mul_mul_conjTranspose_same ?_
  exact vecMul_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
    (isUnit_nonsing_inv_det A hu))

/-- Hansen, p. 724 (example rate): `K = ⌊n^{1/4}⌋`. -/
noncomputable def asy_Kn (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊

/-- Hansen, Theorem 20.4, p. 738 (example): for `K = ⌊n^{1/4}⌋` and `ζ_K = K`,
`ζ_K²K/n = K³/n ≤ n^{−1/4} → 0`. -/
theorem asy_Kn_rate :
    Tendsto (fun n : ℕ => ((asy_Kn n : ℕ) : ℝ) ^ 2 * (asy_Kn n : ℕ) / n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK : ((asy_Kn n : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hK3 : ((asy_Kn n : ℕ) : ℝ) ^ 3 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) * n := by
    calc ((asy_Kn n : ℕ) : ℝ) ^ 3 ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hK 3
      _ = (n : ℝ) ^ (-(1 / 4 : ℝ)) * n := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add_one hn0.ne']
          norm_num
  rw [div_le_iff₀ hn0]
  calc ((asy_Kn n : ℕ) : ℝ) ^ 2 * (asy_Kn n : ℕ) = ((asy_Kn n : ℕ) : ℝ) ^ 3 := by ring
    _ ≤ _ := hK3

/-- Hansen, Theorems 20.4–20.5, pp. 719–720 (non-vacuity): for `Xᵢ` i.i.d. `U[−1, 1]`, the
power basis, `ζ_K = K` and `K = ⌊n^{1/4}⌋`, every hypothesis of `theorem_20_4` holds, hence
`‖Q̃_K − I_K‖ →p 0` and `‖Q̃_K⁻¹ − I_K‖ →p 0`. -/
theorem asy_theorem_20_4_uniform :
    RandomSample asy_uniformSample (fun i ω => ω i) ∧ (∀ K, Measurable (powerBasis K)) ∧
      (∀ K j, MemLp (fun x => powerBasis K x j) 2 (asy_uniformSample.map fun ω => ω 0)) ∧
      (∀ K, (qXX (asy_uniformSample.map fun ω => ω 0) (powerBasis K)).PosDef) ∧
      (∀ K, ∀ᵐ ω ∂asy_uniformSample,
        zetaSq (asy_uniformSample.map fun ω => ω 0) (powerBasis K) (ω 0) ≤ (K : ℝ) ^ 2) ∧
      TendstoInMeasure asy_uniformSample (fun n ω => snorm (asy_qTilde
        (asy_uniformSample.map fun ω => ω 0) (powerBasis (asy_Kn n)) (fun i ω => ω i) n ω - 1))
        atTop 0 ∧
      TendstoInMeasure asy_uniformSample (fun n ω => snorm ((asy_qTilde
        (asy_uniformSample.map fun ω => ω 0) (powerBasis (asy_Kn n)) (fun i ω => ω i) n ω)⁻¹ -
          1)) atTop 0 := by
  obtain ⟨hP, hX, hmap⟩ := asy_uniformSample_props
  have hb2 : ∀ K j, MemLp (fun x => powerBasis K x j) 2 (asy_uniformSample.map fun ω => ω 0) :=
    fun K j => by rw [hmap]; exact regb_memLp_powerBasis_uniform K j
  have hQ : ∀ K, (qXX (asy_uniformSample.map fun ω => ω 0) (powerBasis K)).PosDef :=
    fun K => by rw [hmap]; exact asy_qXX_powerBasis_uniform_posDef K
  have hζ : ∀ K, ∀ᵐ ω ∂asy_uniformSample,
      zetaSq (asy_uniformSample.map fun ω => ω 0) (powerBasis K) (ω 0) ≤ (K : ℝ) ^ 2 := by
    intro K
    rw [hmap]
    have h := regb_uniform_ae_mem
    rw [← hmap] at h
    exact (ae_of_ae_map (hX.measurable 0).aemeasurable h).mono fun ω hω =>
      regb_zetaSq_powerBasis_uniform_le K hω
  have h4 := theorem_20_4 hX asy_measurable_powerBasis hb2 hQ (ζ := fun K => (K : ℝ)) hζ
    asy_Kn_rate
  exact ⟨hX, asy_measurable_powerBasis, hb2, hQ, hζ, h4, theorem_20_5 h4⟩

/-- Hansen, Assumption 20.1, p. 719 (non-vacuity; footnote 6, a rotation `B_K X_K` of the power
basis): for `X ∼ U[−1, 1]`, the orthonormal Legendre basis `B_K X_K` (`Q_K = I_K`, so
`λ_min(Q_K) = 1`), `ζ_K = K` and `K = ⌊n^{1/4}⌋`, Assumption 20.1 holds
(`ζ_K² log K/n ≤ K³/n → 0`). -/
theorem asy_assumption201_legendre :
    asy_Assumption201 regb_uniform regb_legendreONB (fun K => (K : ℝ)) asy_Kn := by
  refine ⟨⟨1, one_pos, fun K hK => ?_⟩, ?_⟩
  · have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    have h := (asy_lambda_sub_one_le (asy_qXX_isHermitian regb_uniform (regb_legendreONB K))).1
    have e : snorm (qXX regb_uniform (regb_legendreONB K) - 1) = snorm (0 : Matrix (Fin K)
        (Fin K) ℝ) := by rw [regb_qXX_legendreONB, sub_self]
    rw [e] at h
    have h0 : snorm (0 : Matrix (Fin K) (Fin K) ℝ) ≤ 0 :=
      (eq_A_18 _).trans (by simp [fnorm])
    have := abs_le.mp (h.trans h0)
    linarith [this.1]
  · refine squeeze_zero' (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
      asy_Kn_rate
    · have := Real.log_natCast_nonneg (asy_Kn n)
      positivity
    · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rcases Nat.eq_zero_or_pos (asy_Kn n) with h | h
      · simp [h]
      · have := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr h)
        linarith

end Hansen.SeriesRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Consistency and convergence rate (§§20.11–20.12)

Hansen, *Econometrics* (2022), §20.8 ((20.12)–(20.14), Theorem 20.2, pp. 716–717),
§§20.11–20.12, pp. 720–721, and the proofs of Theorems 20.6–20.7 in §20.31, pp. 738–739.

Setting: a random sample of pairs `(Xᵢ, eᵢ)` (`RandomSample P (fun i ω => (X i ω, e i ω))`),
`Yᵢ = m(Xᵢ) + eᵢ`, the law `μ = P.map (X 0)`, bases `b K` as in `MatrixConvergence`. The least
squares coefficient (20.5) is `asy_betaHat = Q̂_K⁻¹n⁻¹∑X_{Ki}Yᵢ`; `β_K` is Chapter 2's
`projCoef μ (b K) m`, equal to the projection coefficient (20.3) of `Y` when `E[X_Ke] = 0`
(`asy_projCoef_Y`); `r_K = m − X_K′β_K` (`asy_rK`, (20.12)), `δ_K² = E[r_K²]` (`asy_deltaSq`,
`asy_delta`, (20.13)), and `ISE(K) = ∫(X_K′β̂_K − m)² dF` (`asy_ise`, (20.22)).

Proved:
* (20.14) `δ_K ≤ δ*_K` (`eq_20_14`) and **Theorem 20.2** for polynomials, splines and linear
  splines (`theorem_20_2`, `theorem_20_2_spline`, `theorem_20_2_linear_spline`, from
  Theorem 20.1);
* (20.43) `E[X_Kr_K] = 0`, (20.44) `ISE = (β̂ − β_K)′Q_K(β̂ − β_K) + δ_K²` (for every coefficient),
  (20.45) in deterministic form (`(β̂ − β)′Q_K(β̂ − β) ≤ (1 − d)⁻²v′Q_K⁻¹v` on
  `‖Q̃_K − I_K‖ ≤ d < 1`), (20.46) `E[v′Q_K⁻¹v] ≤ n⁻¹E[ζ_K(X)²e_K²]`, and the moment bounds of the
  proofs (`asy_zetaSq_moments`);
* **Theorem 20.6** (`theorem_20_6`): `ISE(K) = o_p(1)`; corollary `asy_theorem_20_6_of_rate`
  under `ζ_K²K/n → 0`;
* **Theorem 20.7** (`theorem_20_7`, (20.24)): `ISE(K) = O_p(δ_K² + K/n)`, and (20.25)
  (`theorem_20_7_rate`): `O_p(K⁻⁴ + K/n)` for the power basis and `m ∈ C²`;
* the optimal `K` (p. 721): `K* = (4n)^{1/5}` is the unique minimiser of `K⁻⁴ + K/n`
  (`asy_optimal_K`), the minimum is `≤ 5n^{−4/5}` (`asy_optimal_rate`), doubling `n` multiplies
  `K*` by `2^{1/5} ∈ (1.14, 1.15)` (`asy_optimal_K_double`, "15%"), multiplying `n` by 32 doubles
  `K*` (`asy_optimal_K_mul32`), and the integer minimisers of Figure 20.5 are `2, 3, 4` for
  `n = 10, 30, 150` (`asy_figure_20_5`);
* non-vacuity of the full error model (`asy_theorem_20_7_uniform`): `Xᵢ, eᵢ` independent
  `U[−1, 1]`, any `m ∈ C²`, the power basis and `K = ⌊n^{1/4}⌋` satisfy every hypothesis, so
  `ISE →p 0` and `ISE = O_p(K⁻⁴ + K/n)`.

Departures: `E[e | X] = 0` is used only in the form `E[X_Ke] = 0` (all the proofs need), and
`σ²(x) ≤ σ̄²` in the form `E[g(X)e²] ≤ σ̄²E[g(X)]` for measurable `g ≥ 0` (equivalent to the
conditional bound). Theorems 20.6–20.7 take the conclusion `‖Q̃_K − I_K‖ →p 0` of Theorem 20.4
and `ζ_K²/n → 0` as hypotheses (the book's Assumption 20.1); `λ_max(Q̃_K⁻¹)²` in (20.45) is replaced
by its bound `(1 − ‖Q̃_K − I_K‖)⁻²`, and the proofs use `e_K² ≤ 2r_K² + 2e²` (the constants
change, not the rates). `δ_K² = o(K⁻⁴)` is used through Theorem 20.2 with `α = 2` (the book's
"`m''` uniformly continuous", as `C²` on a compact interval); (20.25) is formalised for
polynomials (splines need a spline `Q_K > 0` instance). `β̂_K` uses Mathlib's convention
`Q̂_K⁻¹ = 0` when `Q̂_K` is singular (an event of vanishing probability).
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace Hansen.SeriesRegression

open Hansen.ConditionalExpectation Econometrics.MatrixAlgebra Econometrics.Asymptotics
  Econometrics.Inequalities

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {S : Type*} [MeasurableSpace S] {k : Type*} [Fintype k] [DecidableEq k]

/-- Hansen, (20.5), p. 708: the least squares coefficient
`β̂_K = Q̂_K⁻¹ n⁻¹∑ᵢ X_K(Xᵢ)Yᵢ` (with Mathlib's convention `Q̂_K⁻¹ = 0` if `Q̂_K` is singular). -/
noncomputable def asy_betaHat (b : S → k → ℝ) (X : ℕ → Ω → S) (Y : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : k → ℝ :=
  (asy_qHat b X n ω)⁻¹ *ᵥ ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω • b (X i ω))

omit [DecidableEq k] in
/-- Hansen, (20.45), p. 739: the score `n⁻¹∑ᵢ X_K(Xᵢ)(Yᵢ − X_K(Xᵢ)′β)` (at `β = β_K`, this is
`n⁻¹X_K′e_K`). -/
noncomputable def asy_score (b : S → k → ℝ) (X : ℕ → Ω → S) (Y : ℕ → Ω → ℝ) (β : k → ℝ)
    (n : ℕ) (ω : Ω) : k → ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (Y i ω - b (X i ω) ⬝ᵥ β) • b (X i ω)

/-- Hansen, (20.12), p. 716: the approximation error `r_K(x) = m(x) − X_K(x)′β_K`, with
`β_K = E[X_KX_K′]⁻¹E[X_Km(X)]` the projection coefficient of `m(X)` on `X_K` (Chapter 2's
`projCoef` for the law `μ` of `X`; equal to the coefficient (20.3) of `Y`, `asy_projCoef_Y`). -/
noncomputable def asy_rK (μ : Measure S) (b : S → k → ℝ) (m : S → ℝ) (x : S) : ℝ :=
  m x - b x ⬝ᵥ projCoef μ b m

/-- Hansen, (20.13), p. 716: `δ_K² = E[r_K(X)²]`. -/
noncomputable def asy_deltaSq (μ : Measure S) (b : S → k → ℝ) (m : S → ℝ) : ℝ :=
  ∫ x, asy_rK μ b m x ^ 2 ∂μ

/-- Hansen, (20.13), p. 716: `δ_K = (E[r_K(X)²])^{1/2}`. -/
noncomputable def asy_delta (μ : Measure S) (b : S → k → ℝ) (m : S → ℝ) : ℝ :=
  √(asy_deltaSq μ b m)

omit [DecidableEq k] in
/-- Hansen, (20.22), p. 720: the integrated squared error `∫(X_K(x)′β − m(x))² dF(x)` of the
series fit with coefficient `β` (`ISE(K)` at `β = β̂_K`). -/
noncomputable def asy_ise (μ : Measure S) (b : S → k → ℝ) (m : S → ℝ) (β : k → ℝ) : ℝ :=
  ∫ x, (b x ⬝ᵥ β - m x) ^ 2 ∂μ

/-- Hansen, (20.13), p. 716: `δ_K² ≥ 0`. -/
theorem asy_deltaSq_nonneg (μ : Measure S) (b : S → k → ℝ) (m : S → ℝ) :
    0 ≤ asy_deltaSq μ b m :=
  integral_nonneg fun _ => sq_nonneg _

/-- Hansen, (20.13), p. 716: `δ_K² = (δ_K)²`. -/
theorem asy_delta_sq (μ : Measure S) (b : S → k → ℝ) (m : S → ℝ) :
    asy_delta μ b m ^ 2 = asy_deltaSq μ b m :=
  Real.sq_sqrt (asy_deltaSq_nonneg μ b m)

/-- Hansen, (20.43), p. 738: `E[X_K r_K] = 0` (`e_K − e = r_K` is a projection error;
Chapter 2's Theorem 2.9.4). -/
theorem eq_20_43 {μ : Measure S} {b : S → k → ℝ} {m : S → ℝ} (h : Assumption21 μ b m) (j : k) :
    ∫ x, b x j * asy_rK μ b m x ∂μ = 0 :=
  (theorem_2_9_4 h).2 j

/-- Hansen, (20.44), p. 739: for every coefficient `β`,
`∫(X_K(x)′β − m(x))² dF = (β − β_K)′Q_K(β − β_K) + δ_K²`. -/
theorem eq_20_44 {μ : Measure S} {b : S → k → ℝ} {m : S → ℝ} (h : Assumption21 μ b m)
    (β : k → ℝ) : asy_ise μ b m β =
      (β - projCoef μ b m) ⬝ᵥ (qXX μ b *ᵥ (β - projCoef μ b m)) + asy_deltaSq μ b m := by
  set γ := β - projCoef μ b m with hγ
  have hr : MemLp (asy_rK μ b m) 2 μ := (theorem_2_9_4 h).1
  have hbγ := lp_memLp_dot h.memLp_X γ
  have e : (fun x => (b x ⬝ᵥ β - m x) ^ 2) = fun x =>
      (b x ⬝ᵥ γ) ^ 2 - 2 * ((b x ⬝ᵥ γ) * asy_rK μ b m x) + asy_rK μ b m x ^ 2 := by
    funext x
    simp only [hγ, asy_rK, dotProduct_sub]
    ring
  have i1 : Integrable (fun x => (b x ⬝ᵥ γ) ^ 2) μ := hbγ.integrable_sq
  have i2 : Integrable (fun x => 2 * ((b x ⬝ᵥ γ) * asy_rK μ b m x)) μ :=
    (hbγ.integrable_mul hr).const_mul 2
  have i3 : Integrable (fun x => asy_rK μ b m x ^ 2) μ := hr.integrable_sq
  have i12 : Integrable (fun x => (b x ⬝ᵥ γ) ^ 2 - 2 * ((b x ⬝ᵥ γ) * asy_rK μ b m x)) μ :=
    i1.sub i2
  rw [asy_ise, e, integral_add i12 i3, integral_sub i1 i2, integral_const_mul,
    lp_integral_dot_mul h.memLp_X hr, qXX_quad h.memLp_X]
  simp only [eq_20_43 h, mul_zero, Finset.sum_const_zero]
  rw [asy_deltaSq]
  ring

/-- Hansen, (20.44), p. 739: `ISE(K) ≥ δ_K²` for every coefficient (`Q_K ≥ 0`). -/
theorem asy_deltaSq_le_ise {μ : Measure S} {b : S → k → ℝ} {m : S → ℝ} (h : Assumption21 μ b m)
    (β : k → ℝ) : asy_deltaSq μ b m ≤ asy_ise μ b m β := by
  rw [eq_20_44 h]
  have := (qXX_posSemidef h.memLp_X).dotProduct_mulVec_nonneg (β - projCoef μ b m)
  simp only [star_trivial] at this
  linarith

/-- Hansen, (20.14), p. 717: if `X ∈ A` almost surely, then `δ_K ≤ δ*_K`: the projection
minimises the mean squared error (Chapter 2's Theorem 2.9.2), so
`E[r_K²] ≤ E[(m − X_K′β)²] ≤ sup_A |m − X_K′β|²` for every `β`. -/
theorem eq_20_14 {μ : Measure S} [IsProbabilityMeasure μ] {K : ℕ} {b : S → Fin K → ℝ}
    {m : S → ℝ} (h : Assumption21 μ b m) {A : Set S} (hA : ∀ᵐ x ∂μ, x ∈ A)
    (hne : ∃ d, 0 ≤ d ∧ ∃ β : Fin K → ℝ, ∀ x ∈ A, |m x - b x ⬝ᵥ β| ≤ d) :
    asy_delta μ b m ≤ deltaStar b m A := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨β, hβ⟩ := basics_exists_le_deltaStar_add hne hε
  have hc : 0 ≤ deltaStar b m A + ε := by have := deltaStar_nonneg b m A; linarith
  have hmin : IsLinearProjCoef μ b m (projCoef μ b m) := (theorem_2_9_2 h _).mpr rfl
  have h1 : asy_deltaSq μ b m ≤ mspe μ b m β := hmin β
  have h2 : mspe μ b m β ≤ (deltaStar b m A + ε) ^ 2 := by
    have hint : Integrable (fun x => (m x - b x ⬝ᵥ β) ^ 2) μ :=
      (h.memLp_Y.sub (lp_memLp_dot h.memLp_X β)).integrable_sq
    calc mspe μ b m β ≤ ∫ _x, (deltaStar b m A + ε) ^ 2 ∂μ := by
          refine integral_mono_ae hint (integrable_const _) ?_
          filter_upwards [hA] with x hx
          exact (sq_le_sq₀ (abs_nonneg _) hc).mpr (hβ x hx) |>.trans' (by rw [sq_abs])
      _ = (deltaStar b m A + ε) ^ 2 := by simp
  rw [asy_delta, ← Real.sqrt_sq hc]
  exact Real.sqrt_le_sqrt (h1.trans h2)

/-- **Theorem 20.2** (Hansen, p. 717), polynomials: if `X ∈ [a, c]` almost surely and
`m ∈ C^α[a, c]`, then `δ_K ≤ δ*_K = o(K^{−α})` for the power basis. -/
theorem theorem_20_2 {μ : Measure ℝ} [IsProbabilityMeasure μ] {a c : ℝ} (hac : a < c)
    (hA : ∀ᵐ x ∂μ, x ∈ Set.Icc a c) {α : ℕ} {m : ℝ → ℝ} (hm : ContDiffOn ℝ α m (Set.Icc a c))
    (h : ∀ K, Assumption21 μ (powerBasis K) m) :
    (∀ K, asy_delta μ (powerBasis K) m ≤ deltaStar (powerBasis K) m (Set.Icc a c)) ∧
      Tendsto (fun K : ℕ => (K : ℝ) ^ α * asy_delta μ (powerBasis K) m) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := c)).exists_bound_of_continuousOn
    hm.continuousOn
  have hle : ∀ K, asy_delta μ (powerBasis K) m ≤ deltaStar (powerBasis K) m (Set.Icc a c) :=
    fun K => eq_20_14 (h K) hA ⟨|C|, abs_nonneg _, 0, fun x hx => by
      rw [dotProduct_zero, sub_zero]
      exact (hC x hx).trans (le_abs_self C)⟩
  refine ⟨hle, squeeze_zero (fun K => by unfold asy_delta; positivity)
    (fun K => mul_le_mul_of_nonneg_left (hle K) (by positivity)) (theorem_20_1_poly hac hm)⟩

/-- **Theorem 20.2** (Hansen, p. 717), splines: if `X ∈ [a, c]` almost surely and
`m ∈ C^α[a, c]` with `α ≤ s`, then for the order-`s` spline basis with `N` evenly spaced knots
(`K = N + s + 1`), `δ_K ≤ δ*_K = o(K^{−α})`. -/
theorem theorem_20_2_spline {μ : Measure ℝ} [IsProbabilityMeasure μ] {a c : ℝ} (hac : a < c)
    (hA : ∀ᵐ x ∂μ, x ∈ Set.Icc a c) {s α : ℕ} (hα : α ≤ s) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ α m (Set.Icc a c))
    (h : ∀ N, Assumption21 μ (splineBasis s N (uniformKnots a c N)) m) :
    Tendsto (fun N : ℕ => ((N + s + 1 : ℕ) : ℝ) ^ α *
      asy_delta μ (splineBasis s N (uniformKnots a c N)) m) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := c)).exists_bound_of_continuousOn
    hm.continuousOn
  have hle : ∀ N, asy_delta μ (splineBasis s N (uniformKnots a c N)) m ≤
      deltaStar (splineBasis s N (uniformKnots a c N)) m (Set.Icc a c) :=
    fun N => eq_20_14 (h N) hA ⟨|C|, abs_nonneg _, 0, fun x hx => by
      rw [dotProduct_zero, sub_zero]
      exact (hC x hx).trans (le_abs_self C)⟩
  exact squeeze_zero (fun N => by unfold asy_delta; positivity)
    (fun N => mul_le_mul_of_nonneg_left (hle N) (by positivity))
    (theorem_20_1_spline hac hα hm)

omit [MeasurableSpace Ω] [MeasurableSpace S] [DecidableEq k] in
/-- Hansen, §20.10, p. 719 (proof step): `Q̂_Kβ = n⁻¹∑ᵢ(X_{Ki}′β)X_{Ki}`. -/
theorem asy_qHat_mulVec (b : S → k → ℝ) (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) (β : k → ℝ) :
    asy_qHat b X n ω *ᵥ β = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (b (X i ω) ⬝ᵥ β) • b (X i ω) := by
  simp only [asy_qHat, asy_sampleGram, smul_mulVec, sum_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul]

omit [MeasurableSpace Ω] [MeasurableSpace S] in
/-- Hansen, (20.45), p. 739 (proof step): if `Q̂_K` is nonsingular then
`Q̂_K(β̂_K − β) = n⁻¹∑ᵢX_{Ki}(Yᵢ − X_{Ki}′β)`. -/
theorem asy_qHat_betaHat_sub (b : S → k → ℝ) (X : ℕ → Ω → S) (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (β : k → ℝ) (hu : IsUnit (asy_qHat b X n ω).det) :
    asy_qHat b X n ω *ᵥ (asy_betaHat b X Y n ω - β) = asy_score b X Y β n ω := by
  rw [mulVec_sub, asy_betaHat, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec,
    asy_qHat_mulVec, asy_score, ← smul_sub, ← Finset.sum_sub_distrib]
  simp only [sub_smul]

omit [MeasurableSpace Ω] in
/-- Hansen, (20.45), p. 739 (deterministic form, Quadratic Inequality (B.18)): if
`‖Q̃_K − I_K‖ ≤ d < 1` then, for every `β`,
`(β̂_K − β)′Q_K(β̂_K − β) ≤ (1 − d)⁻² · v′Q_K⁻¹v` with `v = n⁻¹∑ᵢX_{Ki}(Yᵢ − X_{Ki}′β)`
(at `β = β_K`, `v = n⁻¹X_K′e_K`, and `(1 − d)⁻¹` bounds `λ_max(Q̃_K⁻¹)`). -/
theorem eq_20_45 {μ : Measure S} {b : S → k → ℝ} (hQ : (qXX μ b).PosDef) (X : ℕ → Ω → S)
    (Y : ℕ → Ω → ℝ) (β : k → ℝ) (n : ℕ) (ω : Ω) {d : ℝ}
    (hd : snorm (asy_qTilde μ b X n ω - 1) ≤ d) (hd1 : d < 1) :
    (asy_betaHat b X Y n ω - β) ⬝ᵥ (qXX μ b *ᵥ (asy_betaHat b X Y n ω - β)) ≤
      ((1 - d) ^ 2)⁻¹ * (asy_score b X Y β n ω ⬝ᵥ ((qXX μ b)⁻¹ *ᵥ asy_score b X Y β n ω)) := by
  obtain ⟨hRt, hRR, hRQR, hRu⟩ := asy_qInvSqrt_props hQ
  set R := asy_qInvSqrt μ b with hR
  set Q := qXX μ b with hQdef
  set Qh := asy_qHat b X n ω with hQh
  obtain ⟨hlow, hTu, -, -⟩ := asy_inv_bound hd hd1
  have hQt : asy_qTilde μ b X n ω = R * Qh * R := rfl
  have hQhu : IsUnit Qh.det := by
    rw [hQt, det_mul, det_mul] at hTu
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hTu)
  set γ := asy_betaHat b X Y n ω - β with hγ
  set v := asy_score b X Y β n ω with hv
  have hQγ : Qh *ᵥ γ = v := asy_qHat_betaHat_sub b X Y n ω β hQhu
  set g := R⁻¹ *ᵥ γ with hg
  have hRg : R *ᵥ g = γ := by rw [hg, mulVec_mulVec, mul_nonsing_inv _ hRu, one_mulVec]
  have hTg : asy_qTilde μ b X n ω *ᵥ g = R *ᵥ v := by
    rw [hQt, ← mulVec_mulVec, hRg, ← mulVec_mulVec, hQγ]
  have hquad : γ ⬝ᵥ (Q *ᵥ γ) = g ⬝ᵥ g := by
    rw [← hRg, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hRt, mulVec_mulVec,
      mulVec_mulVec, hRQR, one_mulVec]
  have hRv : (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = v ⬝ᵥ (Q⁻¹ *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hRt, mulVec_mulVec, hRR, dotProduct_comm]
  have h1 := hlow g
  rw [hTg] at h1
  have h2 : (1 - d) ^ 2 * (g ⬝ᵥ g) ≤ (R *ᵥ v) ⬝ᵥ (R *ᵥ v) := by
    rw [← (norms_vnorm_sq g).1, ← (norms_vnorm_sq (R *ᵥ v)).1, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) (norms_vnorm_sq g).2) h1 2
  have hpos : 0 < (1 - d) ^ 2 := by
    have : 0 < 1 - d := by linarith
    positivity
  rw [hquad, le_inv_mul_iff₀ hpos, ← hRv]
  exact h2

omit [DecidableEq k] in
/-- Measurability of `x ↦ X_K(x)′β`. -/
theorem asy_measurable_dot {b : S → k → ℝ} (hb : Measurable b) (β : k → ℝ) :
    Measurable fun x => b x ⬝ᵥ β := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp hb).mul_const _

/-- Measurability of the approximation error `r_K`. -/
theorem asy_measurable_rK {μ : Measure S} {b : S → k → ℝ} (hb : Measurable b) {m : S → ℝ}
    (hm : Measurable m) : Measurable (asy_rK μ b m) :=
  hm.sub (asy_measurable_dot hb _)

/-- A square-integrable function of `X` (under its law) is square integrable under `P`. -/
theorem asy_memLp_comp {X0 : Ω → S} (hX : Measurable X0) {g : S → ℝ}
    (hg : Measurable g) (h : MemLp g 2 (P.map X0)) : MemLp (fun ω => g (X0 ω)) 2 P :=
  (memLp_map_measure_iff hg.aestronglyMeasurable hX.aemeasurable).mp h

/-- Hansen, (20.46), p. 739: for a random sample `(Xᵢ, eᵢ)`, `Yᵢ = m(Xᵢ) + eᵢ` with
`E[X_K e] = 0`, `Q_K > 0` and `ζ_K(X)² ≤ ζ_K²` a.s., the term of (20.45) satisfies
`E[n⁻²e_K′X_KQ_K⁻¹X_K′e_K] ≤ n⁻¹E[ζ_K(X)²e_K²]`, `e_K = r_K(X) + e` (the summands
`X_{Ki}e_{Ki}` are independent with mean zero). -/
theorem eq_20_46 [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) {m : S → ℝ} (hm : Measurable m)
    (hm2 : MemLp m 2 (P.map (X 0))) (he2 : MemLp (e 0) 2 P) {b : S → k → ℝ}
    (hbm : Measurable b) (hb2 : ∀ j, MemLp (fun x => b x j) 2 (P.map (X 0)))
    (hQ : (qXX (P.map (X 0)) b).PosDef) (horth : ∀ j, ∫ ω, b (X 0 ω) j * e 0 ω ∂P = 0)
    {ζ : ℝ} (hζ : ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) b (X 0 ω) ≤ ζ ^ 2) {n : ℕ} (hn : 0 < n) :
    Integrable (fun ω => asy_score b X (fun i ω => m (X i ω) + e i ω)
        (projCoef (P.map (X 0)) b m) n ω ⬝ᵥ ((qXX (P.map (X 0)) b)⁻¹ *ᵥ asy_score b X
          (fun i ω => m (X i ω) + e i ω) (projCoef (P.map (X 0)) b m) n ω)) P ∧
      ∫ ω, asy_score b X (fun i ω => m (X i ω) + e i ω) (projCoef (P.map (X 0)) b m) n ω ⬝ᵥ
          ((qXX (P.map (X 0)) b)⁻¹ *ᵥ asy_score b X (fun i ω => m (X i ω) + e i ω)
            (projCoef (P.map (X 0)) b m) n ω) ∂P ≤
        (n : ℝ)⁻¹ * ∫ ω, zetaSq (P.map (X 0)) b (X 0 ω) *
          (asy_rK (P.map (X 0)) b m (X 0 ω) + e 0 ω) ^ 2 ∂P := by
  set μ := P.map (X 0) with hμ
  set β := projCoef μ b m with hβ
  have hA : Assumption21 μ b m := ⟨hm2, hb2, hQ⟩
  have hX : RandomSample P X := hXe.comp measurable_fst
  have hX0 : Measurable (X 0) := hX.measurable 0
  have he0 : Measurable (e 0) := (hXe.comp measurable_snd).measurable 0
  obtain ⟨hRt, hRR, -, -⟩ := asy_qInvSqrt_props hQ
  set R := asy_qInvSqrt μ b with hR
  have hrm := asy_measurable_rK (μ := μ) hbm hm
  set G : S × ℝ → ℝ := fun p => asy_rK μ b m p.1 + p.2 with hG
  have hGm : Measurable G := (hrm.comp measurable_fst).add measurable_snd
  have hRb := asy_measurable_mulVec hbm R
  set W : k → S × ℝ → ℝ := fun j p => (R *ᵥ b p.1) j * G p with hW
  have hWm : ∀ j, Measurable (W j) := fun j =>
    (((measurable_pi_apply j).comp hRb).comp measurable_fst).mul hGm
  have hWs : ∀ j, RandomSample P (fun i ω => W j (X i ω, e i ω)) := fun j => hXe.comp (hWm j)
  -- square integrability
  have hr2 : MemLp (fun ω => asy_rK μ b m (X 0 ω)) 2 P :=
    asy_memLp_comp hX0 hrm (theorem_2_9_4 hA).1
  have hG2 : MemLp (fun ω => G (X 0 ω, e 0 ω)) 2 P := hr2.add he2
  have hcoord : ∀ j, ∀ᵐ ω ∂P, ‖(R *ᵥ b (X 0 ω)) j‖ ≤ |ζ| := fun j => hζ.mono fun ω hω => by
    rw [Real.norm_eq_abs, ← sq_le_sq]
    refine le_trans ?_ hω
    rw [← asy_qInvSqrt_dot hQ, dotProduct, sq]
    exact Finset.single_le_sum (f := fun i => (R *ᵥ b (X 0 ω)) i * (R *ᵥ b (X 0 ω)) i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
  have hW2 : ∀ j, MemLp (fun ω => W j (X 0 ω, e 0 ω)) 2 P := fun j =>
    hG2.of_le_mul ((hWm j).comp (hX0.prodMk he0)).aestronglyMeasurable
      ((hcoord j).mono fun ω hω => by
        change ‖(R *ᵥ b (X 0 ω)) j * G (X 0 ω, e 0 ω)‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hω (norm_nonneg _))
  -- mean zero
  have hb2P : ∀ a, MemLp (fun ω => b (X 0 ω) a) 2 P := fun a =>
    asy_memLp_comp hX0 ((measurable_pi_apply a).comp hbm) (hb2 a)
  have hmean : ∀ j, ∫ ω, W j (X 0 ω, e 0 ω) ∂P = 0 := by
    intro j
    have e1 : (fun ω => W j (X 0 ω, e 0 ω)) = fun ω => ∑ a, R j a *
        (b (X 0 ω) a * asy_rK μ b m (X 0 ω) + b (X 0 ω) a * e 0 ω) := by
      funext ω
      simp only [hW, hG, mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hi1 : ∀ a, Integrable (fun ω => b (X 0 ω) a * asy_rK μ b m (X 0 ω)) P := fun a =>
      (hb2P a).integrable_mul hr2
    have hi2 : ∀ a, Integrable (fun ω => b (X 0 ω) a * e 0 ω) P := fun a =>
      (hb2P a).integrable_mul he2
    have hi : ∀ a, Integrable (fun ω => R j a *
        (b (X 0 ω) a * asy_rK μ b m (X 0 ω) + b (X 0 ω) a * e 0 ω)) P := fun a =>
      ((hi1 a).add (hi2 a)).const_mul _
    rw [e1, integral_finsetSum _ fun a _ => hi a]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [integral_const_mul, integral_add (hi1 a) (hi2 a), horth a]
    have hmap : ∫ ω, b (X 0 ω) a * asy_rK μ b m (X 0 ω) ∂P =
        ∫ x, b x a * asy_rK μ b m x ∂μ := by
      have hf : Measurable fun x => b x a * asy_rK μ b m x :=
        ((measurable_pi_apply a).comp hbm).mul hrm
      exact (integral_map hX0.aemeasurable hf.aestronglyMeasurable).symm
    rw [hmap, eq_20_43 hA a]
    ring
  -- the quadratic form as a sum of squared sample means
  have hform : ∀ ω, asy_score b X (fun i ω => m (X i ω) + e i ω) β n ω ⬝ᵥ
      ((qXX μ b)⁻¹ *ᵥ asy_score b X (fun i ω => m (X i ω) + e i ω) β n ω) =
      ∑ j, ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W j (X i ω, e i ω) -
        ∫ ω', W j (X 0 ω', e 0 ω') ∂P) ^ 2 := by
    intro ω
    set v := asy_score b X (fun i ω => m (X i ω) + e i ω) β n ω with hv
    have hRv : (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = v ⬝ᵥ ((qXX μ b)⁻¹ *ᵥ v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hRt, mulVec_mulVec, hRR, dotProduct_comm]
    have hRvj : ∀ j, (R *ᵥ v) j = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W j (X i ω, e i ω) := by
      intro j
      rw [hv, asy_score, mulVec_smul, mulVec_sum]
      simp only [mulVec_smul, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hW, hG, asy_rK]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [← hRv, dotProduct]
    simp only [hmean, sub_zero, hRvj, sq]
  have hcore := fun j => asy_sampleMean_sq (hWs j) (hW2 j) hn
  have hint : Integrable (fun ω => asy_score b X (fun i ω => m (X i ω) + e i ω) β n ω ⬝ᵥ
      ((qXX μ b)⁻¹ *ᵥ asy_score b X (fun i ω => m (X i ω) + e i ω) β n ω)) P := by
    simp only [hform]
    exact integrable_finsetSum _ fun j _ => (hcore j).1
  refine ⟨hint, ?_⟩
  simp only [hform]
  rw [integral_finsetSum _ fun j _ => (hcore j).1]
  have hsq : ∀ j, Integrable (fun ω => W j (X 0 ω, e 0 ω) ^ 2) P :=
    fun j => (hW2 j).integrable_sq
  calc ∑ j, ∫ ω, ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W j (X i ω, e i ω) -
        ∫ ω', W j (X 0 ω', e 0 ω') ∂P) ^ 2 ∂P
      ≤ ∑ j, (n : ℝ)⁻¹ * ∫ ω, W j (X 0 ω, e 0 ω) ^ 2 ∂P :=
        Finset.sum_le_sum fun j _ => (hcore j).2
    _ = (n : ℝ)⁻¹ * ∫ ω, zetaSq μ b (X 0 ω) * (asy_rK μ b m (X 0 ω) + e 0 ω) ^ 2 ∂P := by
        rw [← Finset.mul_sum, ← integral_finsetSum _ fun j _ => hsq j]
        congr 2
        funext ω
        rw [← asy_qInvSqrt_dot hQ, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by simp only [hW, hG]; ring

/-- Measurability of `x ↦ ζ_K(x)²`. -/
theorem asy_measurable_zetaSq (μ : Measure S) {b : S → k → ℝ} (hb : Measurable b) :
    Measurable (zetaSq μ b) := by
  unfold zetaSq
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp hb).mul
    ((measurable_pi_apply j).comp (asy_measurable_mulVec hb _))

/-- Hansen, (20.46), p. 739, and proof of Theorem 20.7, p. 739 (moment bounds): with
`ζ_K(X)² ≤ ζ_K²` a.s., `E[ζ_K(X)²e²] ≤ ζ_K²E[e²]` and
`E[ζ_K(X)²e_K²] ≤ 2ζ_K²δ_K² + 2E[ζ_K(X)²e²]` (`e_K = r_K + e`, `(a + b)² ≤ 2a² + 2b²`). -/
theorem asy_zetaSq_moments [IsProbabilityMeasure P] {X0 : Ω → S} (hX0 : Measurable X0)
    {e0 : Ω → ℝ} (he2 : MemLp e0 2 P) {m : S → ℝ} (hm : Measurable m)
    (hm2 : MemLp m 2 (P.map X0)) {b : S → k → ℝ} (hbm : Measurable b)
    (hb2 : ∀ j, MemLp (fun x => b x j) 2 (P.map X0)) (hQ : (qXX (P.map X0) b).PosDef) {ζ : ℝ}
    (hζ : ∀ᵐ ω ∂P, zetaSq (P.map X0) b (X0 ω) ≤ ζ ^ 2) :
    Integrable (fun ω => zetaSq (P.map X0) b (X0 ω) * e0 ω ^ 2) P ∧
      ∫ ω, zetaSq (P.map X0) b (X0 ω) * e0 ω ^ 2 ∂P ≤ ζ ^ 2 * ∫ ω, e0 ω ^ 2 ∂P ∧
      Integrable (fun ω => zetaSq (P.map X0) b (X0 ω) *
        (asy_rK (P.map X0) b m (X0 ω) + e0 ω) ^ 2) P ∧
      ∫ ω, zetaSq (P.map X0) b (X0 ω) * (asy_rK (P.map X0) b m (X0 ω) + e0 ω) ^ 2 ∂P ≤
        2 * ζ ^ 2 * asy_deltaSq (P.map X0) b m +
          2 * ∫ ω, zetaSq (P.map X0) b (X0 ω) * e0 ω ^ 2 ∂P := by
  set μ := P.map X0 with hμ
  have hA : Assumption21 μ b m := ⟨hm2, hb2, hQ⟩
  have hz := (asy_measurable_zetaSq μ hbm).comp hX0
  have hz0 : ∀ ω, 0 ≤ zetaSq μ b (X0 ω) := fun ω => regb_zetaSq_nonneg hb2 _
  have hrm := asy_measurable_rK (μ := μ) hbm hm
  have hr2 : MemLp (fun ω => asy_rK μ b m (X0 ω)) 2 P :=
    asy_memLp_comp hX0 hrm (theorem_2_9_4 hA).1
  have key : ∀ f : Ω → ℝ, Integrable f P → (∀ ω, 0 ≤ f ω) →
      Integrable (fun ω => zetaSq μ b (X0 ω) * f ω) P ∧
        ∫ ω, zetaSq μ b (X0 ω) * f ω ∂P ≤ ζ ^ 2 * ∫ ω, f ω ∂P := by
    intro f hf hf0
    have hle : ∀ᵐ ω ∂P, zetaSq μ b (X0 ω) * f ω ≤ ζ ^ 2 * f ω :=
      hζ.mono fun ω hω => mul_le_mul_of_nonneg_right hω (hf0 ω)
    have hint : Integrable (fun ω => zetaSq μ b (X0 ω) * f ω) P := by
      refine Integrable.mono' (hf.const_mul (ζ ^ 2))
        (hz.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
      filter_upwards [hle] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hz0 ω) (hf0 ω))]
      exact hω
    refine ⟨hint, ?_⟩
    rw [← integral_const_mul]
    exact integral_mono_ae hint (hf.const_mul _) hle
  obtain ⟨hi1, hb1⟩ := key _ he2.integrable_sq fun ω => sq_nonneg _
  obtain ⟨hi2, hb2'⟩ := key _ hr2.integrable_sq fun ω => sq_nonneg _
  obtain ⟨hi3, -⟩ := key _ (hr2.add he2).integrable_sq fun ω => sq_nonneg _
  refine ⟨hi1, hb1, hi3, ?_⟩
  have hδ : ∫ ω, asy_rK μ b m (X0 ω) ^ 2 ∂P = asy_deltaSq μ b m := by
    rw [asy_deltaSq, hμ, integral_map hX0.aemeasurable (hrm.pow_const 2).aestronglyMeasurable]
  calc ∫ ω, zetaSq μ b (X0 ω) * (asy_rK μ b m (X0 ω) + e0 ω) ^ 2 ∂P
      ≤ ∫ ω, 2 * (zetaSq μ b (X0 ω) * asy_rK μ b m (X0 ω) ^ 2) +
          2 * (zetaSq μ b (X0 ω) * e0 ω ^ 2) ∂P := by
        refine integral_mono hi3 ((hi2.const_mul 2).add (hi1.const_mul 2)) fun ω => ?_
        have h0 := hz0 ω
        have : (asy_rK μ b m (X0 ω) + e0 ω) ^ 2 ≤
            2 * asy_rK μ b m (X0 ω) ^ 2 + 2 * e0 ω ^ 2 := by
          nlinarith [sq_nonneg (asy_rK μ b m (X0 ω) - e0 ω)]
        nlinarith [mul_le_mul_of_nonneg_left this h0]
    _ = 2 * ∫ ω, zetaSq μ b (X0 ω) * asy_rK μ b m (X0 ω) ^ 2 ∂P +
          2 * ∫ ω, zetaSq μ b (X0 ω) * e0 ω ^ 2 ∂P := by
        rw [integral_add (hi2.const_mul 2) (hi1.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ 2 * ζ ^ 2 * asy_deltaSq μ b m + 2 * ∫ ω, zetaSq μ b (X0 ω) * e0 ω ^ 2 ∂P := by
        rw [← hδ]
        nlinarith [hb2']

/-- Hansen, Theorem 20.6, p. 739 (proof step; Markov and the event `‖Q̃_K − I_K‖ < η`): if
`dₙ →p 0`, `Tₙ →p 0` and `|qₙ| ≤ c|Tₙ|` whenever `|dₙ| < η`, then `qₙ →p 0`. -/
theorem asy_tendstoInMeasure_of_dom {d T q : ℕ → Ω → ℝ} (hd : TendstoInMeasure P d atTop 0)
    (hT : TendstoInMeasure P T atTop 0) {η c : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hdom : ∀ᶠ n in atTop, ∀ ω, |d n ω| < η → |q n ω| ≤ c * |T n ω|) :
    TendstoInMeasure P q atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hd hT ⊢
  intro ε hε
  have hlim := (hd η hη).add (hT (ε / c) (div_pos hε hc))
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) (hdom.mono fun n hn => ?_)
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  have h1 : ε ≤ |q n ω| := by simpa using hω
  by_cases h : η ≤ |d n ω|
  · exact Or.inl (by simpa using h)
  · refine Or.inr ?_
    have h2 := (h1.trans (hn ω (not_le.mp h)))
    have : ε / c ≤ |T n ω| := by rw [div_le_iff₀ hc]; linarith
    simpa using this

/-- Hansen, Theorem 20.7, p. 739 (proof step): if `dₙ →p 0`, `Uₙ = O_p(1)` and
`|Vₙ| ≤ c|Uₙ| + c′` whenever `|dₙ| < η`, then `Vₙ = O_p(1)`. -/
theorem asy_isOpOne_of_dom {d U V : ℕ → Ω → ℝ} (hd : TendstoInMeasure P d atTop 0)
    (hU : IsOpOne P U) {η c c' : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hdom : ∀ᶠ n in atTop, ∀ ω, |d n ω| < η → |V n ω| ≤ c * |U n ω| + c') :
    IsOpOne P V := by
  rw [tendstoInMeasure_iff_norm] at hd
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact ⟨0, Eventually.of_forall fun _ => le_top⟩
  obtain ⟨M, hM⟩ := hU (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨c * M + c', ?_⟩
  filter_upwards [hM, (ENNReal.tendsto_nhds_zero.1 (hd η hη)) (ε / 2) (ENNReal.half_pos hε.ne'),
    hdom] with n h1 h2 h3
  calc P {ω | c * M + c' < ‖V n ω‖}
      ≤ P ({ω | η ≤ ‖d n ω - (0 : Ω → ℝ) ω‖} ∪ {ω | M < ‖U n ω‖}) := by
        refine measure_mono fun ω hω => ?_
        have hV : c * M + c' < |V n ω| := by simpa using hω
        by_cases h : η ≤ |d n ω|
        · exact Or.inl (by simpa using h)
        · refine Or.inr ?_
          have h4 := hV.trans_le (h3 ω (not_le.mp h))
          have : M < |U n ω| := by
            by_contra hcon
            have := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hc.le
            linarith
          simpa using this
    _ ≤ P {ω | η ≤ ‖d n ω - (0 : Ω → ℝ) ω‖} + P {ω | M < ‖U n ω‖} := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h2 h1
    _ = ε := ENNReal.add_halves ε

omit [MeasurableSpace Ω] in
/-- Hansen, (20.44)–(20.45), p. 739 (proof step): on `‖Q̃_K − I_K‖ < 1/2`,
`0 ≤ ISE(K) − δ_K² ≤ 4 · v′Q_K⁻¹v` (`v` the score at `β_K`), and `v′Q_K⁻¹v ≥ 0`. -/
theorem asy_ise_sub_le {μ : Measure S} {b : S → k → ℝ} {m : S → ℝ} (h : Assumption21 μ b m)
    (X : ℕ → Ω → S) (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ asy_score b X Y (projCoef μ b m) n ω ⬝ᵥ
        ((qXX μ b)⁻¹ *ᵥ asy_score b X Y (projCoef μ b m) n ω) ∧
      0 ≤ asy_ise μ b m (asy_betaHat b X Y n ω) - asy_deltaSq μ b m ∧
      (snorm (asy_qTilde μ b X n ω - 1) < 1 / 2 →
        asy_ise μ b m (asy_betaHat b X Y n ω) - asy_deltaSq μ b m ≤
          4 * (asy_score b X Y (projCoef μ b m) n ω ⬝ᵥ
            ((qXX μ b)⁻¹ *ᵥ asy_score b X Y (projCoef μ b m) n ω))) := by
  set v := asy_score b X Y (projCoef μ b m) n ω
  have hT0 : 0 ≤ v ⬝ᵥ ((qXX μ b)⁻¹ *ᵥ v) := by
    have := h.posDef.inv.posSemidef.dotProduct_mulVec_nonneg v
    simpa using this
  have e := eq_20_44 h (asy_betaHat b X Y n ω)
  refine ⟨hT0, by linarith [asy_deltaSq_le_ise h (asy_betaHat b X Y n ω)], fun hd => ?_⟩
  set d := snorm (asy_qTilde μ b X n ω - 1)
  have hd0 : 0 ≤ d := asy_snorm_nonneg _
  have h45 := eq_20_45 h.posDef X Y (projCoef μ b m) n ω (le_refl d) (by linarith)
  have hc : ((1 - d) ^ 2)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by nlinarith) (by norm_num)]
    nlinarith
  rw [e, add_sub_cancel_right]
  exact h45.trans (mul_le_mul_of_nonneg_right hc hT0)

/-- **Theorem 20.6** (Hansen, p. 720; proof pp. 738–739): for a random sample `(Xᵢ, eᵢ)` with
`Yᵢ = m(Xᵢ) + eᵢ`, `E[m(X)²], E[e²] < ∞`, `E[X_K e] = 0`, measurable square-integrable bases with
`Q_K > 0` and `ζ_K(X)² ≤ ζ_K²` a.s., if `‖Q̃_K − I_K‖ →p 0` (Theorem 20.4), `ζ_K²/n → 0` and
`δ_K → 0`, then `ISE(K) = o_p(1)` (20.23). -/
theorem theorem_20_6 [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) {m : S → ℝ} (hm : Measurable m)
    (hm2 : MemLp m 2 (P.map (X 0))) (he2 : MemLp (e 0) 2 P) {b : (K : ℕ) → S → Fin K → ℝ}
    (hbm : ∀ K, Measurable (b K)) (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef)
    (horth : ∀ K j, ∫ ω, b K (X 0 ω) j * e 0 ω ∂P = 0) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2) {Kn : ℕ → ℕ}
    (hQt : TendstoInMeasure P
      (fun n ω => snorm (asy_qTilde (P.map (X 0)) (b (Kn n)) X n ω - 1)) atTop 0)
    (hζn : Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 / n) atTop (𝓝 0))
    (hδ : Tendsto (fun n => asy_delta (P.map (X 0)) (b (Kn n)) m) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => asy_ise (P.map (X 0)) (b (Kn n)) m
      (asy_betaHat (b (Kn n)) X (fun i ω => m (X i ω) + e i ω) n ω)) atTop 0 := by
  set μ := P.map (X 0) with hμ
  set Y : ℕ → Ω → ℝ := fun i ω => m (X i ω) + e i ω with hY
  have hX : RandomSample P X := hXe.comp measurable_fst
  have hX0 : Measurable (X 0) := hX.measurable 0
  have hA : ∀ K, Assumption21 μ (b K) m := fun K => ⟨hm2, hb2 K, hQ K⟩
  set T : ℕ → Ω → ℝ := fun n ω => asy_score (b (Kn n)) X Y (projCoef μ (b (Kn n)) m) n ω ⬝ᵥ
    ((qXX μ (b (Kn n)))⁻¹ *ᵥ asy_score (b (Kn n)) X Y (projCoef μ (b (Kn n)) m) n ω) with hT
  set C := 2 * ∫ x, m x ^ 2 ∂μ + 2 * ∫ ω, e 0 ω ^ 2 ∂P with hC
  have hδm : ∀ K, asy_deltaSq μ (b K) m ≤ ∫ x, m x ^ 2 ∂μ := fun K => by
    have := (theorem_2_9_2 (hA K) _).mpr rfl 0
    simpa [mspe, asy_deltaSq, asy_rK] using this
  have hET : ∀ n, 0 < n → Integrable (T n) P ∧ ∫ ω, T n ω ∂P ≤ ζ (Kn n) ^ 2 / n * C := by
    intro n hn
    obtain ⟨hi, hb⟩ := eq_20_46 hXe hm hm2 he2 (hbm _) (hb2 _) (hQ _) (horth _) (hζ (Kn n)) hn
    obtain ⟨-, h1, -, h2⟩ := asy_zetaSq_moments hX0 he2 hm hm2 (hbm (Kn n)) (hb2 _) (hQ _)
      (hζ (Kn n))
    refine ⟨hi, hb.trans ?_⟩
    have hζ2 := sq_nonneg (ζ (Kn n))
    have hδK := hδm (Kn n)
    have hI : ∫ ω, zetaSq μ (b (Kn n)) (X 0 ω) * (asy_rK μ (b (Kn n)) m (X 0 ω) + e 0 ω) ^ 2 ∂P
        ≤ ζ (Kn n) ^ 2 * C := by nlinarith
    rw [div_mul_eq_mul_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hI (Nat.cast_nonneg n)
  have hTp : TendstoInMeasure P T atTop 0 := by
    refine asy_tendstoInMeasure_of_moment (p := 1) (V := T) (c := fun n => ζ (Kn n) ^ 2 / n * C)
      (fun n ω => ?_) ?_ ?_ (by simpa using hζn.mul_const C)
    · rw [pow_one, abs_of_nonneg (asy_ise_sub_le (hA (Kn n)) X Y n ω).1]
    · filter_upwards [eventually_gt_atTop 0] with n hn using (hET n hn).1
    · filter_upwards [eventually_gt_atTop 0] with n hn using (hET n hn).2
  have hq := asy_tendstoInMeasure_of_dom (q := fun n ω => asy_ise μ (b (Kn n)) m
      (asy_betaHat (b (Kn n)) X Y n ω) - asy_deltaSq μ (b (Kn n)) m) hQt hTp
    (η := 1 / 2) (c := 4) (by norm_num) (by norm_num) (Eventually.of_forall fun n ω hd => by
      obtain ⟨hT0, hq0, hle⟩ := asy_ise_sub_le (hA (Kn n)) X Y n ω
      rw [abs_of_nonneg hq0, abs_of_nonneg hT0]
      exact hle (by rwa [abs_of_nonneg (asy_snorm_nonneg _)] at hd))
  have hδ2 : Tendsto (fun n => asy_deltaSq μ (b (Kn n)) m) atTop (𝓝 0) := by
    have := hδ.pow 2
    simp only [asy_delta_sq] at this
    simpa using this
  have hsum := stochorder_isop_add hq (modes_tendstoInMeasure_of_tendsto_const (P := P) hδ2)
  simpa only [sub_add_cancel] using hsum

/-- Hansen, Theorems 20.4 and 20.6, pp. 719–720: under the book's proof condition
`ζ_K²K/n → 0` (with `K ≥ 1` eventually), the hypothesis `‖Q̃_K − I_K‖ →p 0` of `theorem_20_6`
holds, so `ISE(K) = o_p(1)`. -/
theorem asy_theorem_20_6_of_rate [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) {m : S → ℝ} (hm : Measurable m)
    (hm2 : MemLp m 2 (P.map (X 0))) (he2 : MemLp (e 0) 2 P) {b : (K : ℕ) → S → Fin K → ℝ}
    (hbm : ∀ K, Measurable (b K)) (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef)
    (horth : ∀ K j, ∫ ω, b K (X 0 ω) j * e 0 ω ∂P = 0) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2) {Kn : ℕ → ℕ}
    (hK : ∀ᶠ n in atTop, 0 < Kn n)
    (hrate : Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 * Kn n / n) atTop (𝓝 0))
    (hδ : Tendsto (fun n => asy_delta (P.map (X 0)) (b (Kn n)) m) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => asy_ise (P.map (X 0)) (b (Kn n)) m
      (asy_betaHat (b (Kn n)) X (fun i ω => m (X i ω) + e i ω) n ω)) atTop 0 := by
  have hX : RandomSample P X := hXe.comp measurable_fst
  refine theorem_20_6 hXe hm hm2 he2 hbm hb2 hQ horth hζ (theorem_20_4 hX hbm hb2 hQ hζ hrate)
    ?_ hδ
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hrate
  filter_upwards [hK] with n hn
  have h1 : (1 : ℝ) ≤ Kn n := by exact_mod_cast hn
  rw [mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) h1) (Nat.cast_nonneg _)
    |>.trans_eq (by ring)

/-- **Theorem 20.7** (Hansen, p. 721; proof p. 739), (20.24): under the hypotheses of
`theorem_20_6` (without `δ_K → 0`), with `K ≥ 1` eventually and the conditional variance bound
`σ²(x) ≤ σ̄²` in the form `E[g(X)e²] ≤ σ̄²E[g(X)]` for every measurable `g ≥ 0` with `E g(X) < ∞`,
`ISE(K) = O_p(δ_K² + K/n)`. -/
theorem theorem_20_7 [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) {m : S → ℝ} (hm : Measurable m)
    (hm2 : MemLp m 2 (P.map (X 0))) (he2 : MemLp (e 0) 2 P) {b : (K : ℕ) → S → Fin K → ℝ}
    (hbm : ∀ K, Measurable (b K)) (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef)
    (horth : ∀ K j, ∫ ω, b K (X 0 ω) j * e 0 ω ∂P = 0) {σ2 : ℝ}
    (hσ : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X 0 ω)) P →
      ∫ ω, g (X 0 ω) * e 0 ω ^ 2 ∂P ≤ σ2 * ∫ ω, g (X 0 ω) ∂P) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2) {Kn : ℕ → ℕ}
    (hK : ∀ᶠ n in atTop, 0 < Kn n)
    (hQt : TendstoInMeasure P
      (fun n ω => snorm (asy_qTilde (P.map (X 0)) (b (Kn n)) X n ω - 1)) atTop 0)
    (hζn : Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 / n) atTop (𝓝 0)) :
    IsOp P (fun n ω => asy_ise (P.map (X 0)) (b (Kn n)) m
      (asy_betaHat (b (Kn n)) X (fun i ω => m (X i ω) + e i ω) n ω))
      (fun n => asy_deltaSq (P.map (X 0)) (b (Kn n)) m + Kn n / n) := by
  set μ := P.map (X 0) with hμ
  set Y : ℕ → Ω → ℝ := fun i ω => m (X i ω) + e i ω with hY
  have hX : RandomSample P X := hXe.comp measurable_fst
  have hX0 : Measurable (X 0) := hX.measurable 0
  have hA : ∀ K, Assumption21 μ (b K) m := fun K => ⟨hm2, hb2 K, hQ K⟩
  set a : ℕ → ℝ := fun n => asy_deltaSq μ (b (Kn n)) m + Kn n / n with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => add_nonneg (asy_deltaSq_nonneg _ _ _) (by positivity)
  set T : ℕ → Ω → ℝ := fun n ω => asy_score (b (Kn n)) X Y (projCoef μ (b (Kn n)) m) n ω ⬝ᵥ
    ((qXX μ (b (Kn n)))⁻¹ *ᵥ asy_score (b (Kn n)) X Y (projCoef μ (b (Kn n)) m) n ω) with hT
  have hT0 : ∀ n ω, 0 ≤ T n ω := fun n ω => (asy_ise_sub_le (hA (Kn n)) X Y n ω).1
  -- `σ̄² ≥ 0`
  have hσ0 : 0 ≤ σ2 := by
    have h1 := hσ (fun _ => 1) measurable_const (fun _ => zero_le_one) (integrable_const _)
    simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    exact (integral_nonneg fun ω => sq_nonneg (e 0 ω)).trans h1
  -- `E[ζ_K(X)²e²] ≤ σ̄²K`
  have hzK : ∀ K, ∫ ω, zetaSq μ (b K) (X 0 ω) * e 0 ω ^ 2 ∂P ≤ σ2 * K := by
    intro K
    have hzm := asy_measurable_zetaSq μ (hbm K)
    have hz0 : ∀ x, 0 ≤ zetaSq μ (b K) x := fun x => regb_zetaSq_nonneg (hb2 K) x
    have hzi : Integrable (fun ω => zetaSq μ (b K) (X 0 ω)) P := by
      refine Integrable.mono' (integrable_const (ζ K ^ 2)) (hzm.comp hX0).aestronglyMeasurable ?_
      filter_upwards [hζ K] with ω hω
      rwa [Real.norm_eq_abs, abs_of_nonneg (hz0 _)]
    have hEz : ∫ ω, zetaSq μ (b K) (X 0 ω) ∂P = K := by
      rw [← integral_map hX0.aemeasurable hzm.aestronglyMeasurable, ← hμ,
        regb_integral_zetaSq (hb2 K) ((isUnit_iff_isUnit_det _).mp (hQ K).isUnit),
        Fintype.card_fin]
    have := hσ _ hzm hz0 hzi
    rwa [hEz] at this
  have hTint : ∀ n, Integrable (T n) P := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : T 0 = fun _ => 0 := by funext ω; simp [hT, asy_score]
      rw [this]
      exact integrable_const _
    · exact (eq_20_46 hXe hm hm2 he2 (hbm _) (hb2 _) (hQ _) (horth _) (hζ (Kn n)) hn).1
  set C := 2 + 2 * σ2 with hC
  have hET : ∀ᶠ n in atTop, ∫ ω, T n ω ∂P ≤ C * a n := by
    filter_upwards [eventually_gt_atTop 0, (hζn.eventually (gt_mem_nhds one_pos))] with n hn hr
    obtain ⟨-, hb⟩ := eq_20_46 hXe hm hm2 he2 (hbm _) (hb2 _) (hQ _) (horth _) (hζ (Kn n)) hn
    obtain ⟨-, -, -, h2⟩ := asy_zetaSq_moments hX0 he2 hm hm2 (hbm (Kn n)) (hb2 _) (hQ _)
      (hζ (Kn n))
    have h3 := hzK (Kn n)
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hδ0 := asy_deltaSq_nonneg μ (b (Kn n)) m
    have hkn : 0 ≤ (Kn n : ℝ) / n := by positivity
    have hr0 : 0 ≤ ζ (Kn n) ^ 2 / n := by positivity
    have e1 : (n : ℝ)⁻¹ * (2 * ζ (Kn n) ^ 2 * asy_deltaSq μ (b (Kn n)) m + 2 * (σ2 * Kn n)) =
        2 * (ζ (Kn n) ^ 2 / n) * asy_deltaSq μ (b (Kn n)) m + 2 * σ2 * ((Kn n : ℝ) / n) := by
      ring
    have h4 : (n : ℝ)⁻¹ * ∫ ω, zetaSq μ (b (Kn n)) (X 0 ω) *
        (asy_rK μ (b (Kn n)) m (X 0 ω) + e 0 ω) ^ 2 ∂P ≤
        (n : ℝ)⁻¹ * (2 * ζ (Kn n) ^ 2 * asy_deltaSq μ (b (Kn n)) m + 2 * (σ2 * Kn n)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [e1] at h4
    refine hb.trans (h4.trans ?_)
    rw [ha, hC]
    nlinarith
  set U : ℕ → Ω → ℝ := fun n ω => (a n)⁻¹ * T n ω with hU
  have hU0 : ∀ n ω, 0 ≤ U n ω := fun n ω => mul_nonneg (inv_nonneg.mpr (ha0 n)) (hT0 n ω)
  have hUop : IsOpOne P U := by
    have h611 := theorem_6_11 (P := P) (Z := U) (a := fun _ => (1 : ℝ)) (δ := 1) one_pos
      (fun _ => one_pos) (fun n => by
        simp only [Real.rpow_one, Real.norm_eq_abs]
        exact ((hTint n).const_mul _).abs)
      ⟨C, ?_⟩
    · simpa [IsOp] using h611
    filter_upwards [hET, hK, eventually_gt_atTop 0] with n hn hKn hn0
    have hapos : 0 < a n := by
      have : (0 : ℝ) < Kn n / n := div_pos (Nat.cast_pos.mpr hKn) (Nat.cast_pos.mpr hn0)
      linarith [asy_deltaSq_nonneg μ (b (Kn n)) m]
    simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (hU0 n _), mul_one]
    rw [hU, integral_const_mul, inv_mul_le_iff₀ hapos, mul_comm]
    exact hn
  unfold IsOp
  refine asy_isOpOne_of_dom hQt hUop (η := 1 / 2) (c := 4) (c' := 1) (by norm_num) (by norm_num)
    ?_
  filter_upwards [hK, eventually_gt_atTop 0] with n hKn hn0 ω hd
  have hapos : 0 < a n := by
    have : (0 : ℝ) < Kn n / n := div_pos (Nat.cast_pos.mpr hKn) (Nat.cast_pos.mpr hn0)
    linarith [asy_deltaSq_nonneg μ (b (Kn n)) m]
  obtain ⟨-, hq0, hle⟩ := asy_ise_sub_le (hA (Kn n)) X Y n ω
  have hle' := hle (by rwa [abs_of_nonneg (asy_snorm_nonneg _)] at hd)
  have hδa : asy_deltaSq μ (b (Kn n)) m ≤ a n := by
    have : (0 : ℝ) ≤ Kn n / n := by positivity
    rw [ha]; linarith
  have hδ0 := asy_deltaSq_nonneg μ (b (Kn n)) m
  rw [smul_eq_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hapos.le) (by linarith)),
    abs_of_nonneg (hU0 n ω), hU]
  have h1 : (a n)⁻¹ * asy_deltaSq μ (b (Kn n)) m ≤ 1 := by
    rw [inv_mul_le_iff₀ hapos, mul_one]; exact hδa
  have h2 : (a n)⁻¹ * (asy_ise μ (b (Kn n)) m (asy_betaHat (b (Kn n)) X Y n ω) -
      asy_deltaSq μ (b (Kn n)) m) ≤ (a n)⁻¹ * (4 * T n ω) :=
    mul_le_mul_of_nonneg_left hle' (inv_nonneg.mpr hapos.le)
  nlinarith

/-- **Theorem 20.2** (Hansen, p. 717), linear splines: if `X ∈ [a, c]` almost surely and
`m ∈ C²[a, c]`, then for the linear spline basis with `N` evenly spaced knots (`K = N + 2`),
`δ_K ≤ δ*_K ≤ O(K⁻²)`. -/
theorem theorem_20_2_linear_spline {μ : Measure ℝ} [IsProbabilityMeasure μ] {a c : ℝ}
    (hac : a < c) (hA : ∀ᵐ x ∂μ, x ∈ Set.Icc a c) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 2 m (Set.Icc a c))
    (h : ∀ N, Assumption21 μ (splineBasis 1 N (uniformKnots a c N)) m) :
    ∃ C : ℝ, ∀ N : ℕ, ((N + 2 : ℕ) : ℝ) ^ 2 *
      asy_delta μ (splineBasis 1 N (uniformKnots a c N)) m ≤ C := by
  obtain ⟨C, hC⟩ := theorem_20_1_linear_spline hac hm
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := c)).exists_bound_of_continuousOn
    hm.continuousOn
  refine ⟨C, fun N => le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hC N)⟩
  exact eq_20_14 (h N) hA ⟨|B|, abs_nonneg _, 0, fun x hx => by
    rw [dotProduct_zero, sub_zero]
    exact (hB x hx).trans (le_abs_self B)⟩

/-- Hansen, §20.12, p. 721 (proof step): `O_p(aₙ)` is preserved by enlarging the rate,
`aₙ ≤ a′ₙ` with `aₙ > 0` eventually. -/
theorem asy_isOp_mono {Z : ℕ → Ω → ℝ} {a a' : ℕ → ℝ} (hZ : IsOp P Z a)
    (ha : ∀ᶠ n in atTop, 0 < a n) (hle : ∀ᶠ n in atTop, a n ≤ a' n) : IsOp P Z a' := by
  intro ε hε
  obtain ⟨M, -, hev⟩ := IsOpOne.exists_pos (Z := fun n ω => (a n)⁻¹ • Z n ω) hZ hε
  refine ⟨M, ?_⟩
  filter_upwards [hev, ha, hle] with n h1 h2 h3
  refine (measure_mono fun ω hω => ?_).trans h1
  have hω' : M < ‖(a' n)⁻¹ • Z n ω‖ := hω
  change M < ‖(a n)⁻¹ • Z n ω‖
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (h2.trans_le h3)] at hω'
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2]
  exact hω'.trans_le (mul_le_mul_of_nonneg_right (inv_anti₀ h2 h3) (norm_nonneg _))

/-- **Theorem 20.7** (Hansen, p. 721), (20.25), polynomials: if moreover `X ∈ [a, c]` a.s.,
`m ∈ C²[a, c]` (measurable), the basis is the power basis and `K → ∞`, then
`ISE(K) = O_p(K⁻⁴ + K/n)` (Theorem 20.2 with `α = 2`: `δ_K² = o(K⁻⁴)`). -/
theorem theorem_20_7_rate [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) {a c : ℝ} (hac : a < c)
    (hsupp : ∀ᵐ x ∂(P.map (X 0)), x ∈ Set.Icc a c) {m : ℝ → ℝ} (hm : Measurable m)
    (hmC : ContDiffOn ℝ 2 m (Set.Icc a c)) (he2 : MemLp (e 0) 2 P)
    (hQ : ∀ K, (qXX (P.map (X 0)) (powerBasis K)).PosDef)
    (horth : ∀ K j, ∫ ω, powerBasis K (X 0 ω) j * e 0 ω ∂P = 0) {σ2 : ℝ}
    (hσ : ∀ g : ℝ → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X 0 ω)) P →
      ∫ ω, g (X 0 ω) * e 0 ω ^ 2 ∂P ≤ σ2 * ∫ ω, g (X 0 ω) ∂P) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (powerBasis K) (X 0 ω) ≤ ζ K ^ 2) {Kn : ℕ → ℕ}
    (hKinf : Tendsto Kn atTop atTop)
    (hQt : TendstoInMeasure P
      (fun n ω => snorm (asy_qTilde (P.map (X 0)) (powerBasis (Kn n)) X n ω - 1)) atTop 0)
    (hζn : Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 / n) atTop (𝓝 0)) :
    IsOp P (fun n ω => asy_ise (P.map (X 0)) (powerBasis (Kn n)) m
      (asy_betaHat (powerBasis (Kn n)) X (fun i ω => m (X i ω) + e i ω) n ω))
      (fun n => ((Kn n : ℝ) ^ 4)⁻¹ + Kn n / n) := by
  have hX : RandomSample P X := hXe.comp measurable_fst
  have hX0 : Measurable (X 0) := hX.measurable 0
  have : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff hX0.aemeasurable).mpr inferInstance
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := c)).exists_bound_of_continuousOn
    hmC.continuousOn
  have hm2 : MemLp m 2 (P.map (X 0)) :=
    MemLp.of_bound hm.aestronglyMeasurable B (hsupp.mono fun x hx => hB x hx)
  have hb2 : ∀ K j, MemLp (fun x => powerBasis K x j) 2 (P.map (X 0)) := fun K j =>
    regb_memLp_of_continuous hsupp (by unfold powerBasis; fun_prop)
  have hA : ∀ K, Assumption21 (P.map (X 0)) (powerBasis K) m := fun K => ⟨hm2, hb2 K, hQ K⟩
  have hK : ∀ᶠ n in atTop, 0 < Kn n := hKinf.eventually (eventually_gt_atTop 0)
  have h7 := theorem_20_7 hXe hm hm2 he2 asy_measurable_powerBasis hb2 hQ horth hσ hζ hK hQt hζn
  have h2 := ((theorem_20_2 hac hsupp (α := 2) hmC hA).2.comp hKinf).eventually
    (gt_mem_nhds one_pos)
  refine asy_isOp_mono h7 ?_ ?_
  · filter_upwards [hK, eventually_gt_atTop 0] with n hKn hn
    have : (0 : ℝ) < Kn n / n := div_pos (Nat.cast_pos.mpr hKn) (Nat.cast_pos.mpr hn)
    linarith [asy_deltaSq_nonneg (P.map (X 0)) (powerBasis (Kn n)) m]
  · filter_upwards [h2, hK] with n hn hKn
    simp only [Function.comp_apply] at hn
    have hKp : (0 : ℝ) < (Kn n : ℝ) ^ 4 := by
      have : (0 : ℝ) < Kn n := Nat.cast_pos.mpr hKn
      positivity
    have hd0 : 0 ≤ asy_delta (P.map (X 0)) (powerBasis (Kn n)) m := Real.sqrt_nonneg _
    have hsq : ((Kn n : ℝ) ^ 2 * asy_delta (P.map (X 0)) (powerBasis (Kn n)) m) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ (Kn n : ℝ) ^ 2 * asy_delta (P.map (X 0)) (powerBasis (Kn n)) m := by
        positivity
      nlinarith
    rw [← asy_delta_sq]
    have h4 : asy_delta (P.map (X 0)) (powerBasis (Kn n)) m ^ 2 * (Kn n : ℝ) ^ 4 ≤ 1 := by
      nlinarith [hsq]
    have : asy_delta (P.map (X 0)) (powerBasis (Kn n)) m ^ 2 ≤ ((Kn n : ℝ) ^ 4)⁻¹ := by
      calc asy_delta (P.map (X 0)) (powerBasis (Kn n)) m ^ 2
          = asy_delta (P.map (X 0)) (powerBasis (Kn n)) m ^ 2 * (Kn n : ℝ) ^ 4 *
              ((Kn n : ℝ) ^ 4)⁻¹ := by field_simp
        _ ≤ 1 * ((Kn n : ℝ) ^ 4)⁻¹ := by gcongr
        _ = ((Kn n : ℝ) ^ 4)⁻¹ := one_mul _
    linarith

/-! ### The optimal number of series terms (§20.12) -/

/-- Hansen, (20.25), p. 721: the ISE rate bound `K⁻⁴ + K/n` (squared bias plus variance). -/
noncomputable def asy_iseRate (n K : ℝ) : ℝ := (K ^ 4)⁻¹ + K / n

/-- Hansen, §20.12, p. 721 (proof step): if `K*⁵ = 4n` then
`K⁻⁴ + K/n − (K*⁻⁴ + K*/n) = (K − K*)²(4K³ + 3K²K* + 2KK*² + K*³)/(K⁴K*⁵)`. -/
theorem asy_iseRate_sub {n Ks K : ℝ} (hKs : 0 < Ks) (hK : 0 < K) (h5 : Ks ^ 5 = 4 * n) :
    asy_iseRate n K - asy_iseRate n Ks =
      (K - Ks) ^ 2 * (4 * K ^ 3 + 3 * K ^ 2 * Ks + 2 * K * Ks ^ 2 + Ks ^ 3) /
        (K ^ 4 * Ks ^ 5) := by
  have hn : n = Ks ^ 5 / 4 := by linarith
  subst hn
  unfold asy_iseRate
  field_simp
  ring

/-- Hansen, §20.12, p. 721: "the sequence which minimizes this bound is `K ∼ n^{1/5}`": for
`n > 0`, `K* = (4n)^{1/5}` is the unique minimiser of `K⁻⁴ + K/n` over `K > 0` (first-order
condition `4K⁻⁵ = 1/n`). -/
theorem asy_optimal_K {n : ℝ} (hn : 0 < n) :
    0 < (4 * n) ^ (1 / 5 : ℝ) ∧ ((4 * n) ^ (1 / 5 : ℝ)) ^ 5 = 4 * n ∧
      ∀ K, 0 < K → asy_iseRate n ((4 * n) ^ (1 / 5 : ℝ)) ≤ asy_iseRate n K ∧
        (asy_iseRate n K = asy_iseRate n ((4 * n) ^ (1 / 5 : ℝ)) → K = (4 * n) ^ (1 / 5 : ℝ)) := by
  set Ks := (4 * n) ^ (1 / 5 : ℝ) with hKsd
  have hKs : 0 < Ks := Real.rpow_pos_of_pos (by positivity) _
  have h5 : Ks ^ 5 = 4 * n := by
    rw [hKsd, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  refine ⟨hKs, h5, fun K hK => ?_⟩
  have e := asy_iseRate_sub hKs hK h5
  have hc : 0 < 4 * K ^ 3 + 3 * K ^ 2 * Ks + 2 * K * Ks ^ 2 + Ks ^ 3 := by positivity
  have hd : 0 < K ^ 4 * Ks ^ 5 := by positivity
  refine ⟨?_, fun heq => ?_⟩
  · have : 0 ≤ asy_iseRate n K - asy_iseRate n Ks := by rw [e]; positivity
    linarith
  · rw [heq, sub_self, eq_comm, div_eq_zero_iff] at e
    rcases e with e | e
    · rcases mul_eq_zero.mp e with e | e
      · exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp e)
      · exact absurd e hc.ne'
    · exact absurd e hd.ne'

/-- Hansen, §20.12, p. 721: "with this choice we obtain the optimal integrated squared error
`O_p(n^{−4/5})`": at `K* = (4n)^{1/5}`, `K*⁻⁴ + K*/n = 5(4n)^{−4/5} ≤ 5n^{−4/5}`. -/
theorem asy_optimal_rate {n : ℝ} (hn : 0 < n) :
    asy_iseRate n ((4 * n) ^ (1 / 5 : ℝ)) ≤ 5 * n ^ (-(4 / 5 : ℝ)) := by
  obtain ⟨hKs, h5, -⟩ := asy_optimal_K hn
  set Ks := (4 * n) ^ (1 / 5 : ℝ) with hKsd
  have hval : asy_iseRate n Ks = 5 / Ks ^ 4 := by
    have hn' : n = Ks ^ 5 / 4 := by linarith
    unfold asy_iseRate
    rw [hn']
    field_simp
    ring
  have h4 : Ks ^ 4 = (4 * n) ^ (4 / 5 : ℝ) := by
    rw [hKsd, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hle : n ^ (4 / 5 : ℝ) ≤ Ks ^ 4 := by
    rw [h4]
    exact Real.rpow_le_rpow hn.le (by linarith) (by norm_num)
  rw [hval, Real.rpow_neg hn.le, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hn _) hle

/-- Hansen, §20.12, p. 721: "doubling your sample size implies a 15% increase in the optimal
number of coefficients": `K*(2n) = 2^{1/5}K*(n)` with `1.14 < 2^{1/5} < 1.15`. -/
theorem asy_optimal_K_double {n : ℝ} (hn : 0 < n) :
    (4 * (2 * n)) ^ (1 / 5 : ℝ) = 2 ^ (1 / 5 : ℝ) * (4 * n) ^ (1 / 5 : ℝ) ∧
      (1.14 : ℝ) < 2 ^ (1 / 5 : ℝ) ∧ (2 : ℝ) ^ (1 / 5 : ℝ) < 1.15 := by
  have h5 : ((2 : ℝ) ^ (1 / 5 : ℝ)) ^ 5 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h0 : 0 ≤ (2 : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_nonneg (by norm_num) _
  refine ⟨?_, ?_, ?_⟩
  · rw [show 4 * (2 * n) = 2 * (4 * n) by ring, Real.mul_rpow (by norm_num) (by positivity)]
  · by_contra h
    have := pow_le_pow_left₀ h0 (not_lt.mp h) 5
    rw [h5] at this
    norm_num at this
  · by_contra h
    have := pow_le_pow_left₀ (by norm_num) (not_lt.mp h) 5
    rw [h5] at this
    norm_num at this

/-- Hansen, §20.12, p. 721: "to obtain a doubling in the optimal number of coefficients you
need to multiply the sample size by 32": `K*(32n) = 2K*(n)`. -/
theorem asy_optimal_K_mul32 {n : ℝ} (hn : 0 < n) :
    (4 * (32 * n)) ^ (1 / 5 : ℝ) = 2 * (4 * n) ^ (1 / 5 : ℝ) := by
  rw [show 4 * (32 * n) = 2 ^ 5 * (4 * n) by ring, Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Hansen, Figure 20.5, p. 721: over integers `K ≥ 1`, the minimisers of `K⁻⁴ + K/n` are
`K = 2, 3, 4` for `n = 10, 30, 150` (strictly, all other `K` give a larger bound). -/
theorem asy_figure_20_5 :
    (∀ K : ℕ, 1 ≤ K → K ≠ 2 → asy_iseRate 10 2 < asy_iseRate 10 K) ∧
      (∀ K : ℕ, 1 ≤ K → K ≠ 3 → asy_iseRate 30 3 < asy_iseRate 30 K) ∧
      (∀ K : ℕ, 1 ≤ K → K ≠ 4 → asy_iseRate 150 4 < asy_iseRate 150 K) := by
  have big : ∀ (n : ℝ) (K : ℕ) (K₀ : ℕ), 0 < n → K₀ ≤ K →
      (K₀ : ℝ) / n ≤ asy_iseRate n K := by
    intro n K K₀ hn hK
    unfold asy_iseRate
    have : (K₀ : ℝ) / n ≤ K / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hK) hn.le
    have : (0 : ℝ) ≤ ((K : ℝ) ^ 4)⁻¹ := by positivity
    linarith
  refine ⟨fun K h1 h2 => ?_, fun K h1 h2 => ?_, fun K h1 h2 => ?_⟩
  · rcases (show K = 1 ∨ 3 ≤ K by omega) with rfl | h
    · unfold asy_iseRate; norm_num
    · refine lt_of_lt_of_le ?_ (big 10 K 3 (by norm_num) h)
      unfold asy_iseRate; norm_num
  · rcases (show K = 1 ∨ K = 2 ∨ 4 ≤ K by omega) with rfl | rfl | h
    · unfold asy_iseRate; norm_num
    · unfold asy_iseRate; norm_num
    · refine lt_of_lt_of_le ?_ (big 30 K 4 (by norm_num) h)
      unfold asy_iseRate; norm_num
  · rcases (show K = 1 ∨ K = 2 ∨ K = 3 ∨ 5 ≤ K by omega) with rfl | rfl | rfl | h
    · unfold asy_iseRate; norm_num
    · unfold asy_iseRate; norm_num
    · unfold asy_iseRate; norm_num
    · refine lt_of_lt_of_le ?_ (big 150 K 5 (by norm_num) h)
      unfold asy_iseRate; norm_num

/-! ### A concrete instance of the full error model -/

/-- Hansen, §§20.11–20.12 (example): the law of an i.i.d. sequence of pairs `(Xᵢ, eᵢ)` with `Xᵢ`
and `eᵢ` independent `U[−1, 1]`, the product `∏ (U[−1, 1] ⊗ U[−1, 1])` on `(ℝ × ℝ)^ℕ`. -/
noncomputable def asy_uniformPairs : Measure (ℕ → ℝ × ℝ) := by
  have : IsProbabilityMeasure regb_uniform := regb_uniform_isProbabilityMeasure
  exact Measure.infinitePi fun _ => regb_uniform.prod regb_uniform

/-- Hansen, §§20.11–20.12 (example): the coordinates of `asy_uniformPairs` are a random sample of
pairs; `X` and `e` are each `U[−1, 1]`; the pair has the product law. -/
theorem asy_uniformPairs_props :
    IsProbabilityMeasure asy_uniformPairs ∧
      RandomSample asy_uniformPairs (fun i ω => ((ω i).1, (ω i).2)) ∧
      asy_uniformPairs.map (fun ω => ω 0) = regb_uniform.prod regb_uniform ∧
      asy_uniformPairs.map (fun ω => (ω 0).1) = regb_uniform ∧
      asy_uniformPairs.map (fun ω => (ω 0).2) = regb_uniform := by
  have : IsProbabilityMeasure regb_uniform := regb_uniform_isProbabilityMeasure
  obtain ⟨h1, h2⟩ := randomSample_coord (regb_uniform.prod regb_uniform)
  have h0 : asy_uniformPairs.map (fun ω => ω 0) = regb_uniform.prod regb_uniform :=
    (h2 0).map_eq
  have hm0 : Measurable fun ω : ℕ → ℝ × ℝ => ω 0 := measurable_pi_apply 0
  refine ⟨by unfold asy_uniformPairs; infer_instance, h1, h0, ?_, ?_⟩
  · rw [show (fun ω : ℕ → ℝ × ℝ => (ω 0).1) = Prod.fst ∘ fun ω => ω 0 from rfl,
      ← Measure.map_map measurable_fst hm0, h0, Measure.map_fst_prod]
    simp
  · rw [show (fun ω : ℕ → ℝ × ℝ => (ω 0).2) = Prod.snd ∘ fun ω => ω 0 from rfl,
      ← Measure.map_map measurable_snd hm0, h0, Measure.map_snd_prod]
    simp

/-- Hansen, Theorems 20.6–20.7, pp. 720–721 (non-vacuity): for `Xᵢ, eᵢ` independent
`U[−1, 1]` (so `E[e | X] = 0`, `σ²(x) = 1/3 ≤ 1`), `Yᵢ = m(Xᵢ) + eᵢ` with `m ∈ C²`, the power
basis, `ζ_K = K` and `K = ⌊n^{1/4}⌋`, the error hypotheses `E[X_K e] = 0` and
`E[g(X)e²] ≤ E[g(X)]` hold, and the conclusions of Theorems 20.6 and 20.7 (20.25) follow:
`ISE(K) →p 0` and `ISE(K) = O_p(K⁻⁴ + K/n)`. -/
theorem asy_theorem_20_7_uniform {m : ℝ → ℝ} (hm : ContDiff ℝ 2 m) :
    (∀ K (j : Fin K), ∫ ω, powerBasis K (ω 0).1 j * (ω 0).2 ∂asy_uniformPairs = 0) ∧
      (∀ g : ℝ → ℝ, Measurable g → (∀ x, 0 ≤ g x) →
        Integrable (fun ω : ℕ → ℝ × ℝ => g (ω 0).1) asy_uniformPairs →
        ∫ ω, g (ω 0).1 * (ω 0).2 ^ 2 ∂asy_uniformPairs ≤
          1 * ∫ ω, g (ω 0).1 ∂asy_uniformPairs) ∧
      TendstoInMeasure asy_uniformPairs (fun n ω => asy_ise
        (asy_uniformPairs.map fun ω => (ω 0).1) (powerBasis (asy_Kn n)) m
        (asy_betaHat (powerBasis (asy_Kn n)) (fun i ω => (ω i).1)
          (fun i ω => m (ω i).1 + (ω i).2) n ω)) atTop 0 ∧
      IsOp asy_uniformPairs (fun n ω => asy_ise
        (asy_uniformPairs.map fun ω => (ω 0).1) (powerBasis (asy_Kn n)) m
        (asy_betaHat (powerBasis (asy_Kn n)) (fun i ω => (ω i).1)
          (fun i ω => m (ω i).1 + (ω i).2) n ω))
        (fun n => (((asy_Kn n : ℕ) : ℝ) ^ 4)⁻¹ + (asy_Kn n : ℕ) / n) := by
  have : IsProbabilityMeasure regb_uniform := regb_uniform_isProbabilityMeasure
  obtain ⟨hP, hXe, h0, hX, he⟩ := asy_uniformPairs_props
  set P := asy_uniformPairs
  have hXs : RandomSample P (fun i ω => (ω i).1) := hXe.comp measurable_fst
  have hX0 : Measurable fun ω : ℕ → ℝ × ℝ => (ω 0).1 := hXs.measurable 0
  have he0 : Measurable fun ω : ℕ → ℝ × ℝ => (ω 0).2 := (hXe.comp measurable_snd).measurable 0
  have hmm : Measurable m := hm.continuous.measurable
  have hsupp : ∀ᵐ x ∂(P.map fun ω => (ω 0).1), x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [hX]; exact regb_uniform_ae_mem
  have hesupp : ∀ᵐ ω ∂P, (ω 0).2 ∈ Set.Icc (-1 : ℝ) 1 := by
    have h := regb_uniform_ae_mem
    rw [← he] at h
    exact ae_of_ae_map he0.aemeasurable h
  have he2 : MemLp (fun ω : ℕ → ℝ × ℝ => (ω 0).2) 2 P :=
    MemLp.of_bound he0.aestronglyMeasurable 1 (hesupp.mono fun ω hω => by
      rw [Real.norm_eq_abs]; exact abs_le.mpr hω)
  have hb2 : ∀ K j, MemLp (fun x => powerBasis K x j) 2 (P.map fun ω => (ω 0).1) :=
    fun K j => by rw [hX]; exact regb_memLp_powerBasis_uniform K j
  have hm2 : MemLp m 2 (P.map fun ω => (ω 0).1) := by
    rw [hX]; exact regb_memLp_of_continuous regb_uniform_ae_mem hm.continuous
  have hQ : ∀ K, (qXX (P.map fun ω => (ω 0).1) (powerBasis K)).PosDef :=
    fun K => by rw [hX]; exact asy_qXX_powerBasis_uniform_posDef K
  have hζ : ∀ K, ∀ᵐ ω ∂P,
      zetaSq (P.map fun ω => (ω 0).1) (powerBasis K) (ω 0).1 ≤ (K : ℝ) ^ 2 := by
    intro K
    rw [hX]
    have h := regb_uniform_ae_mem
    rw [← hX] at h
    exact (ae_of_ae_map hX0.aemeasurable h).mono fun ω hω =>
      regb_zetaSq_powerBasis_uniform_le K hω
  -- `E[X_K e] = 0` by independence and `E[e] = 0`
  have horth : ∀ K (j : Fin K), ∫ ω, powerBasis K (ω 0).1 j * (ω 0).2 ∂P = 0 := by
    intro K j
    have hF : Measurable fun p : ℝ × ℝ => powerBasis K p.1 j * p.2 :=
      (((measurable_pi_apply j).comp (asy_measurable_powerBasis K)).comp measurable_fst).mul
        measurable_snd
    have hI := integral_map (μ := P) (φ := fun ω : ℕ → ℝ × ℝ => ω 0)
      (f := fun p : ℝ × ℝ => powerBasis K p.1 j * p.2) (measurable_pi_apply 0).aemeasurable
      hF.aestronglyMeasurable
    refine hI.symm.trans ?_
    rw [h0, integral_prod_mul (fun x => powerBasis K x j) (fun y => y), regb_integral_uniform
        (fun y => y), integral_id]
    norm_num
  have hσ : ∀ g : ℝ → ℝ, Measurable g → (∀ x, 0 ≤ g x) →
      Integrable (fun ω : ℕ → ℝ × ℝ => g (ω 0).1) P →
      ∫ ω, g (ω 0).1 * (ω 0).2 ^ 2 ∂P ≤ 1 * ∫ ω, g (ω 0).1 ∂P := by
    intro g _ hg0 hgi
    rw [one_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => by
      have := hg0 (ω 0).1; positivity) hgi (hesupp.mono fun ω hω => ?_)
    have : (ω 0).2 ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]; exact abs_le.mpr hω
    exact mul_le_of_le_one_right (hg0 _) this
  have hKinf : Tendsto asy_Kn atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp
      tendsto_natCast_atTop_atTop)
  have hrate := asy_Kn_rate
  have hQt := theorem_20_4 hXs asy_measurable_powerBasis hb2 hQ (ζ := fun K => (K : ℝ)) hζ hrate
  have hζn : Tendsto (fun n : ℕ => ((asy_Kn n : ℕ) : ℝ) ^ 2 / n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hrate
    rcases Nat.eq_zero_or_pos (asy_Kn n) with h | h
    · simp [h]
    · have h1 : (1 : ℝ) ≤ (asy_Kn n : ℕ) := by exact_mod_cast h
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) h1)
        (Nat.cast_nonneg _)
  have hA : ∀ K, Assumption21 (P.map fun ω => (ω 0).1) (powerBasis K) m :=
    fun K => ⟨hm2, hb2 K, hQ K⟩
  have h2 := theorem_20_2 (by norm_num : (-1 : ℝ) < 1) hsupp (α := 2)
    hm.contDiffOn hA
  have hδ : Tendsto (fun n => asy_delta (P.map fun ω => (ω 0).1) (powerBasis (asy_Kn n)) m)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => Real.sqrt_nonneg _) ?_
      (h2.2.comp hKinf)
    filter_upwards [hKinf.eventually (eventually_gt_atTop 0)] with n hn
    have h1 : (1 : ℝ) ≤ ((asy_Kn n : ℕ) : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn)
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) h1
  refine ⟨horth, hσ, ?_, ?_⟩
  · exact theorem_20_6 hXe hmm hm2 he2 asy_measurable_powerBasis hb2 hQ horth hζ hQt hζn hδ
  · exact theorem_20_7_rate hXe (by norm_num : (-1 : ℝ) < 1) hsupp hmm hm.contDiffOn he2 hQ
      horth hσ hζ hKinf hQt hζn

/-- Hansen, (20.3), p. 708: the projection coefficient of `Y = m(X) + e` on `X_K`,
`β_K = E[X_KX_K′]⁻¹E[X_KY]` (Chapter 2's `projCoef` under `P`), equals the projection
coefficient of `m(X)` on `X_K` under the law of `X` when `E[X_K e] = 0`. -/
theorem asy_projCoef_Y [IsProbabilityMeasure P] {X0 : Ω → S} (hX0 : Measurable X0)
    {e0 : Ω → ℝ} (he2 : MemLp e0 2 P) {m : S → ℝ} (hm : Measurable m)
    (hm2 : MemLp m 2 (P.map X0)) {b : S → k → ℝ} (hbm : Measurable b)
    (hb2 : ∀ j, MemLp (fun x => b x j) 2 (P.map X0))
    (horth : ∀ j, ∫ ω, b (X0 ω) j * e0 ω ∂P = 0) :
    projCoef P (fun ω => b (X0 ω)) (fun ω => m (X0 ω) + e0 ω) = projCoef (P.map X0) b m := by
  have hbj : ∀ j, Measurable fun x => b x j := fun j => (measurable_pi_apply j).comp hbm
  have hXX : qXX P (fun ω => b (X0 ω)) = qXX (P.map X0) b := by
    ext i j
    simp only [qXX]
    exact (integral_map hX0.aemeasurable ((hbj i).mul (hbj j)).aestronglyMeasurable).symm
  have hXY : qXY P (fun ω => b (X0 ω)) (fun ω => m (X0 ω) + e0 ω) = qXY (P.map X0) b m := by
    funext i
    simp only [qXY, mul_add]
    have hbP := asy_memLp_comp hX0 (hbj i) (hb2 i)
    have hmP := asy_memLp_comp hX0 hm hm2
    have i1 : Integrable (fun ω => b (X0 ω) i * m (X0 ω)) P := hbP.integrable_mul hmP
    have i2 : Integrable (fun ω => b (X0 ω) i * e0 ω) P := hbP.integrable_mul he2
    rw [integral_add i1 i2, horth i, add_zero]
    exact (integral_map hX0.aemeasurable ((hbj i).mul hm).aestronglyMeasurable).symm
  rw [projCoef, projCoef, hXX, hXY]

end Hansen.SeriesRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Asymptotic normality (§§20.13–20.15)

Hansen, *Econometrics* (2022), §§20.13–20.15, pp. 721–724, and the proofs of Theorems 20.8 and
20.10 in §20.31, pp. 739–742.

Setting as in `Consistency`: a random sample of pairs `(Xᵢ, eᵢ)`, `Yᵢ = m(Xᵢ) + eᵢ`, the law
`μ` of `X`, bases `X_K = b K` with `Q_K > 0` and `ζ_K(X)² ≤ ζ_K²` a.s., `β_K = projCoef μ (b K) m`,
`r_K = asy_rK`. `E[e | X] = 0` is used as `E[g(X)e] = 0` for every measurable `g` with
`E[g(X)²] < ∞`. `Ω_K = E[X_KX_K′e²]` is `norm_omegaK` and `V_K = a_K′Q_K⁻¹Ω_KQ_K⁻¹a_K` is
`norm_VK`, equal to `E[(a_K′Q_K⁻¹X_K)²e²]` (`norm_VK_eq`).

Proved:
* **Assumption 20.2** (`norm_Assumption202`) in unconditional form (see its docstring), and its
  consequence `E[e² | X] ≤ σ̄²` (`norm_sigmaBar`);
* (20.52) `V_K ≥ σ²a_K′Q_K⁻¹a_K` (`eq_20_52`), and the linear-functional bookkeeping
  `θ = a_K′β_K + a(r_K)`, `θ̂_K = a_K′β̂_K` (`norm_linear_functional`);
* the CLT for the leading term (20.47) by Lindeberg–Feller with the Lindeberg check (20.51)
  (`norm_clt`); the remainder (20.48) through a conditional-variance bound given the regressors
  (`norm_condVar_sum`: independence of `(Xᵢ, eᵢ)` from the other pairs and Fubini) on the event
  `‖Q̃_K − I_K‖ ≤ η` (`norm_det_bound`, `norm_term_48`); the remainder (20.49) via (20.46) with
  `e = 0`, i.e. `E[n s′Q_K⁻¹s] ≤ E[ζ_K(X)²r_K²] ≤ 2ζ_K²δ_K²` (`norm_term_49`);
* **Theorem 20.8** (`theorem_20_8`, `theorem_20_8_functional` for `θ = a(m)`, and
  `norm_theorem_20_8_of_rate` under `ζ_K²K/n → 0`);
* **Theorem 20.9** (`theorem_20_9`) and the homoskedastic simplification `V_K(x) = σ²ζ_K(x)²`
  (`norm_homoskedastic_V`, p. 724);
* (20.56) `V_K(x) ≥ ζ_K(x)²σ²` (`eq_20_56`), (20.57) `|r_K(x)| ≤ (1 + ζ_K(x))δ*_K ≤ 2ζ_K(x)δ*_K`
  (`eq_20_57`), and **Theorem 20.10** (`theorem_20_10`);
* non-vacuity (`norm_uniform_instance`): `X, e` independent `U[−1, 1]`, `m` a polynomial, the
  power basis, `K = ⌊n^{1/4}⌋`, `x₀ ∈ [−1, 1]` satisfy Assumption 20.2 and every hypothesis of
  Theorems 20.8–20.10, with `V_K(x) = ζ_K(x)²/3`.

Departures: as in `theorem_20_6`, Assumption 20.1 enters through its consequences
`‖Q̃_K − I_K‖ →p 0` (Theorem 20.4) and `ζ_K²/n → 0`, taken as hypotheses (corollary under the
book's proof rate `ζ_K²K/n → 0`); Assumption 20.2.3 `ζ_Kδ_K → 0` is stated along `K → ∞`, with
`K = Kₙ → ∞`; Theorem 20.8 is stated for `a_K ≠ 0` eventually (for `K = 0` there is no nonzero
`a_K`). (20.26) is proved in the equivalent form `√n(a_K′β̂_K − a_K′β_K)/V_K^{1/2}` and translated
by linearity. In (20.48) the book's bound `σ̄²‖I − Q̃_K‖‖Q̃_K⁻¹ − I‖` is replaced by the bound
`6σ̄²η²/σ²` on `‖Q̃_K − I_K‖ ≤ η ≤ 1/2` (truncation, then Chebyshev); in (20.49) the
`λ_max(Q̃_K⁻¹)` factor is bounded by `2` on `‖Q̃_K − I_K‖ < 1/2`, and `E[r_K²ζ_K(X)²]` by
`2ζ_K²δ_K²` (constants only). Theorem 20.10 additionally assumes that the basis contains the
constant (giving `ζ_K(x) ≥ 1`, used without comment in the last step of (20.57)), that `x` lies in
the set `A` (containing the support of `X`) on which `δ*_K` is computed, and that `m` is bounded on
`A` (so that `δ*_K` is finite). `β̂_K` uses Mathlib's convention `Q̂_K⁻¹ = 0` when `Q̂_K` is
singular.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace Hansen.SeriesRegression

open Hansen.ConditionalExpectation Econometrics.MatrixAlgebra Econometrics.Asymptotics
  Econometrics.Inequalities

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {S : Type*} [MeasurableSpace S] {k : Type*} [Fintype k] [DecidableEq k]

/-! ### The asymptotic variance `V_K` and (20.52) -/

/-- Hansen, §20.13, p. 722: `Ω_K = E[X_KX_K′e²]`. -/
noncomputable def norm_omegaK (P : Measure Ω) (X0 : Ω → S) (e0 : Ω → ℝ) (b : S → k → ℝ) :
    Matrix k k ℝ :=
  fun i j => ∫ ω, b (X0 ω) i * b (X0 ω) j * e0 ω ^ 2 ∂P

/-- Hansen, §20.13, p. 722: the asymptotic variance `V_K = a_K′Q_K⁻¹Ω_KQ_K⁻¹a_K`, with
`Q_K = E[X_KX_K′]` for the law of `X`. -/
noncomputable def norm_VK (P : Measure Ω) (X0 : Ω → S) (e0 : Ω → ℝ) (b : S → k → ℝ)
    (a : k → ℝ) : ℝ :=
  a ⬝ᵥ (((qXX (P.map X0) b)⁻¹ * norm_omegaK P X0 e0 b * (qXX (P.map X0) b)⁻¹) *ᵥ a)

/-- Hansen, §20.13, p. 722 (proof step): `Q_K⁻¹` is symmetric. -/
theorem norm_qXX_inv_transpose (μ : Measure S) (b : S → k → ℝ) :
    ((qXX μ b)⁻¹)ᵀ = (qXX μ b)⁻¹ := by
  rw [transpose_nonsing_inv, qXX_transpose]

/-- Hansen, (20.15), p. 717 (proof step): each regressor is bounded by the regressor length,
`X_{Kj}(x)² ≤ ζ_K(x)² E[X_{Kj}²]`. -/
theorem norm_coord_sq_le {μ : Measure S} {b : S → k → ℝ} (hb : ∀ i, MemLp (fun x => b x i) 2 μ)
    (hQ : (qXX μ b).PosDef) (x : S) (i : k) : b x i ^ 2 ≤ zetaSq μ b x * qXX μ b i i := by
  have h := regb_christoffel hb hQ x (Pi.single i 1)
  simp only [dotProduct_single, mul_one] at h
  have e : qXX μ b i i = ∫ y, b y i ^ 2 ∂μ := by simp only [qXX, sq]
  rw [e]
  exact h

/-- Hansen, §20.13, p. 722 (proof step): `Q_K⁻¹a′Q_KQ_K⁻¹a = a′Q_K⁻¹a`. -/
theorem norm_quad_inv {Q : Matrix k k ℝ} (hQ : IsUnit Q.det) (a : k → ℝ) :
    (Q⁻¹ *ᵥ a) ⬝ᵥ (Q *ᵥ (Q⁻¹ *ᵥ a)) = a ⬝ᵥ (Q⁻¹ *ᵥ a) := by
  rw [mulVec_mulVec, mul_nonsing_inv _ hQ, one_mulVec, dotProduct_comm]

/-- Hansen, §20.13, p. 722 (proof step): with `ζ_K(X)² ≤ ζ²` a.s. and `E[e²] < ∞`, every entry
`X_{Ki}X_{Kj}e²` of `Ω_K` is integrable. -/
theorem norm_integrable_entry {X0 : Ω → S} (hX0 : Measurable X0) {e0 : Ω → ℝ}
    (he2 : MemLp e0 2 P) {b : S → k → ℝ} (hbm : Measurable b)
    (hb2 : ∀ j, MemLp (fun x => b x j) 2 (P.map X0)) (hQ : (qXX (P.map X0) b).PosDef) {ζ : ℝ}
    (hζ : ∀ᵐ ω ∂P, zetaSq (P.map X0) b (X0 ω) ≤ ζ ^ 2) (i j : k) :
    Integrable (fun ω => b (X0 ω) i * b (X0 ω) j * e0 ω ^ 2) P := by
  set Q := qXX (P.map X0) b
  have hdiag : ∀ l, 0 ≤ Q l l := fun l => by
    have h := (qXX_posSemidef hb2).dotProduct_mulVec_nonneg (Pi.single l 1)
    simpa [mulVec, dotProduct, Pi.single_apply] using h
  have hbi : Measurable fun ω => b (X0 ω) i := ((measurable_pi_apply i).comp hbm).comp hX0
  have hbj : Measurable fun ω => b (X0 ω) j := ((measurable_pi_apply j).comp hbm).comp hX0
  refine Integrable.mono' (he2.integrable_sq.const_mul (ζ ^ 2 * (Q i i + Q j j)))
    ((hbi.mul hbj).aestronglyMeasurable.mul (he2.aestronglyMeasurable.pow 2)) ?_
  filter_upwards [hζ] with ω hω
  have h1 := norm_coord_sq_le hb2 hQ (X0 ω) i
  have h2 := norm_coord_sq_le hb2 hQ (X0 ω) j
  have h3 := mul_le_mul_of_nonneg_right hω (hdiag i)
  have h4 := mul_le_mul_of_nonneg_right hω (hdiag j)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (e0 ω))]
  have : |b (X0 ω) i * b (X0 ω) j| ≤ ζ ^ 2 * (Q i i + Q j j) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (b (X0 ω) i + b (X0 ω) j),
      sq_nonneg (b (X0 ω) i - b (X0 ω) j)]
  exact mul_le_mul_of_nonneg_right this (sq_nonneg _)

/-- Hansen, §20.13, p. 722 and (20.52), p. 740: `V_K = E[(a_K′Q_K⁻¹X_K)²e²]` (when the entries of
`Ω_K` are integrable). -/
theorem norm_VK_eq {X0 : Ω → S} {e0 : Ω → ℝ} {b : S → k → ℝ}
    (hint : ∀ i j, Integrable (fun ω => b (X0 ω) i * b (X0 ω) j * e0 ω ^ 2) P) (a : k → ℝ) :
    norm_VK P X0 e0 b a =
      ∫ ω, (b (X0 ω) ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a)) ^ 2 * e0 ω ^ 2 ∂P := by
  set Qi := (qXX (P.map X0) b)⁻¹ with hQi
  set c := Qi *ᵥ a with hc
  have hT : Qiᵀ = Qi := norm_qXX_inv_transpose _ _
  have e1 : norm_VK P X0 e0 b a = c ⬝ᵥ (norm_omegaK P X0 e0 b *ᵥ c) := by
    rw [norm_VK, ← hQi, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      hT]
  have e2 : ∀ ω, (b (X0 ω) ⬝ᵥ c) ^ 2 * e0 ω ^ 2 =
      ∑ i, ∑ j, c i * c j * (b (X0 ω) i * b (X0 ω) j * e0 ω ^ 2) := by
    intro ω
    rw [dotProduct, sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e2]
  rw [e1, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hint i j).const_mul _]
  simp only [dotProduct, mulVec, norm_omegaK, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hint i j).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  ring

/-- Hansen, (20.52), p. 740 (proof step): `E[(a′Q_K⁻¹X_K)²] = a′Q_K⁻¹a`. -/
theorem norm_integral_W_sq {X0 : Ω → S} (hX0 : Measurable X0) {b : S → k → ℝ}
    (hbm : Measurable b) (hb2 : ∀ j, MemLp (fun x => b x j) 2 (P.map X0))
    (hQ : (qXX (P.map X0) b).PosDef) (a : k → ℝ) :
    Integrable (fun ω => (b (X0 ω) ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a)) ^ 2) P ∧
      ∫ ω, (b (X0 ω) ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a)) ^ 2 ∂P =
        a ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a) := by
  set c := (qXX (P.map X0) b)⁻¹ *ᵥ a
  have hW := asy_measurable_dot hbm c
  refine ⟨(asy_memLp_comp hX0 hW (lp_memLp_dot hb2 c)).integrable_sq, ?_⟩
  rw [← integral_map hX0.aemeasurable (hW.pow_const 2).aestronglyMeasurable, ← qXX_quad hb2 c,
    norm_quad_inv ((isUnit_iff_isUnit_det _).mp hQ.isUnit)]

/-- Hansen, (20.52), p. 740: under Assumption 20.2.2 in the form `E[g(X)e²] ≥ σ²E[g(X)]`
(`g ≥ 0` measurable), `V_K ≥ σ²a_K′Q_K⁻¹a_K`. -/
theorem eq_20_52 {X0 : Ω → S} (hX0 : Measurable X0) {e0 : Ω → ℝ} {b : S → k → ℝ}
    (hbm : Measurable b) (hb2 : ∀ j, MemLp (fun x => b x j) 2 (P.map X0))
    (hQ : (qXX (P.map X0) b).PosDef)
    (hint : ∀ i j, Integrable (fun ω => b (X0 ω) i * b (X0 ω) j * e0 ω ^ 2) P) {σ2 : ℝ}
    (hσ : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X0 ω)) P →
      σ2 * ∫ ω, g (X0 ω) ∂P ≤ ∫ ω, g (X0 ω) * e0 ω ^ 2 ∂P) (a : k → ℝ) :
    σ2 * (a ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a)) ≤ norm_VK P X0 e0 b a := by
  obtain ⟨hi, he⟩ := norm_integral_W_sq hX0 hbm hb2 hQ a
  rw [norm_VK_eq hint, ← he]
  exact hσ (fun x => (b x ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a)) ^ 2)
    ((asy_measurable_dot hbm _).pow_const 2) (fun x => sq_nonneg _) hi

/-- Hansen, proof of Theorem 20.8, p. 739: for a linear functional `a(·)` of the regression
function and `a_K = (a(X_{K1}), …, a(X_{KK}))′`, linearity gives `θ = a(m) = a_K′β_K + a(r_K)`
(from (20.12)) and `θ̂_K = a(m̂_K) = a_K′β̂_K`. -/
theorem norm_linear_functional (A : (S → ℝ) →ₗ[ℝ] ℝ) (μ : Measure S) (b : S → k → ℝ)
    (m : S → ℝ) (β : k → ℝ) :
    A m = (fun j => A (fun x => b x j)) ⬝ᵥ projCoef μ b m + A (asy_rK μ b m) ∧
      A (fun x => b x ⬝ᵥ β) = (fun j => A (fun x => b x j)) ⬝ᵥ β := by
  have hlin : ∀ γ : k → ℝ, A (fun x => b x ⬝ᵥ γ) = (fun j => A (fun x => b x j)) ⬝ᵥ γ := by
    intro γ
    have e : (fun x => b x ⬝ᵥ γ) = ∑ j, γ j • fun x => b x j := by
      funext x
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [e, map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨?_, hlin β⟩
  have e : m = (fun x => b x ⬝ᵥ projCoef μ b m) + asy_rK μ b m := by
    funext x
    simp only [Pi.add_apply, asy_rK]
    ring
  conv_lhs => rw [e]
  rw [map_add, hlin]

/-! ### Measurability -/

omit [MeasurableSpace S] in
/-- The matrix inverse (Mathlib's `Ring.inverse det • adjugate`) is measurable. -/
theorem norm_measurable_inv : Measurable fun A : Matrix k k ℝ => A⁻¹ := by
  have e : (fun A : Matrix k k ℝ => A⁻¹) = fun A => Ring.inverse A.det • A.adjugate := by
    funext A
    rw [Matrix.inv_def]
  rw [e]
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact (measurable_inv.comp ((continuous_id (X := Matrix k k ℝ)).matrix_det).measurable).mul
    (((continuous_id (X := Matrix k k ℝ)).matrix_adjugate).matrix_elem i j).measurable

omit [MeasurableSpace S] [DecidableEq k] in
/-- `‖A − B‖_F = ‖B − A‖_F`. -/
theorem norm_fnorm_sub_comm (A B : Matrix k k ℝ) : fnorm (A - B) = fnorm (B - A) := by
  unfold fnorm
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.sub_apply]
  ring

omit [MeasurableSpace S] in
/-- `‖A‖ ≤ ‖B‖ + ‖A − B‖_F` (triangle inequality and (A.18)). -/
theorem norm_snorm_le_add (A B : Matrix k k ℝ) : snorm A ≤ snorm B + fnorm (A - B) := by
  rcases Nat.eq_zero_or_pos (Fintype.card k) with h | h
  · rw [norms_snorm_of_card _ (by omega), norms_snorm_of_card _ (by omega), zero_add]
    exact Real.sqrt_nonneg _
  · calc snorm A = snorm (B + (A - B)) := by rw [add_sub_cancel]
      _ ≤ snorm B + snorm (A - B) := norms_snorm_add_le _ _ h
      _ ≤ snorm B + fnorm (A - B) := add_le_add le_rfl (eq_A_18 _)

omit [MeasurableSpace S] in
/-- The spectral norm is continuous (it is `1`-Lipschitz for the Frobenius norm). -/
theorem norm_continuous_snorm : Continuous fun A : Matrix k k ℝ => snorm A := by
  rw [continuous_iff_continuousAt]
  intro A
  have hc : Continuous fun B : Matrix k k ℝ => fnorm (B - A) := by
    unfold fnorm
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _
      fun j _ => ((continuous_id.sub continuous_const).matrix_elem i j).pow 2)
  have h0 : fnorm (A - A) = 0 := by simp [fnorm]
  have hg : Tendsto (fun B : Matrix k k ℝ => fnorm (B - A)) (𝓝 A) (𝓝 0) := by
    have := hc.tendsto A
    rwa [h0] at this
  refine (tendsto_iff_norm_sub_tendsto_zero).2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun B => ?_) hg)
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  constructor
  · have := norm_snorm_le_add B A
    linarith
  · have := norm_snorm_le_add A B
    rw [norm_fnorm_sub_comm] at this
    linarith

/-! ### Assumption 20.2 -/

/-- **Assumption 20.2** (Hansen, p. 722), in unconditional form, for the law of `(X, e)` and
the bases `X_K = b K`, with `ζ_K` a bound for `ζ_K(X)` as in (20.17):
1. uniform conditional square integrability, `lim_{B→∞} sup_x E[e²1{e² > B} | X = x] = 0`: for
   every `η > 0` there is `B` with `E[g(X)e²1{e² > B}] ≤ ηE[g(X)]` (and the left side finite) for
   every measurable `g ≥ 0` with `E[g(X)] < ∞`;
2. `E[e² | X] ≥ σ² > 0`: `σ² > 0` and `E[g(X)e²] ≥ σ²E[g(X)]` for the same `g`;
3. `ζ_Kδ_K = o(1)` as `K → ∞`. -/
def norm_Assumption202 (P : Measure Ω) (X0 : Ω → S) (e0 : Ω → ℝ) (σ2 : ℝ)
    (b : (K : ℕ) → S → Fin K → ℝ) (m : S → ℝ) (ζ : ℕ → ℝ) : Prop :=
  (∀ η, 0 < η → ∃ B : ℝ, ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) →
      Integrable (fun ω => g (X0 ω)) P →
      Integrable (fun ω => g (X0 ω) * {t : ℝ | B < t}.indicator id (e0 ω ^ 2)) P ∧
      ∫ ω, g (X0 ω) * {t : ℝ | B < t}.indicator id (e0 ω ^ 2) ∂P ≤ η * ∫ ω, g (X0 ω) ∂P) ∧
    0 < σ2 ∧
    (∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X0 ω)) P →
      σ2 * ∫ ω, g (X0 ω) ∂P ≤ ∫ ω, g (X0 ω) * e0 ω ^ 2 ∂P) ∧
    Tendsto (fun K => ζ K * asy_delta (P.map X0) (b K) m) atTop (𝓝 0)

omit [DecidableEq k] in
/-- Hansen, proof of Theorem 20.8, p. 741: "Assumption 20.2 implies `E[e² | X] ≤ σ̄² < ∞`": from
Assumption 20.2.1 (with `η = 1`) there is `σ̄² ≥ 0` with `E[g(X)e²] ≤ σ̄²E[g(X)]` (and
`g(X)e²` integrable) for every measurable `g ≥ 0` with `E[g(X)] < ∞`. -/
theorem norm_sigmaBar {X0 : Ω → S} {e0 : Ω → ℝ} (he0 : Measurable e0)
    (h1 : ∀ η, 0 < η → ∃ B : ℝ, ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) →
      Integrable (fun ω => g (X0 ω)) P →
      Integrable (fun ω => g (X0 ω) * {t : ℝ | B < t}.indicator id (e0 ω ^ 2)) P ∧
      ∫ ω, g (X0 ω) * {t : ℝ | B < t}.indicator id (e0 ω ^ 2) ∂P ≤ η * ∫ ω, g (X0 ω) ∂P) :
    ∃ σb : ℝ, 0 ≤ σb ∧ ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) →
      Integrable (fun ω => g (X0 ω)) P → Integrable (fun ω => g (X0 ω) * e0 ω ^ 2) P ∧
        ∫ ω, g (X0 ω) * e0 ω ^ 2 ∂P ≤ σb * ∫ ω, g (X0 ω) ∂P := by
  obtain ⟨B, hB⟩ := h1 1 one_pos
  refine ⟨max B 0 + 1, by positivity, fun g hg hg0 hgi => ?_⟩
  obtain ⟨hi1, hb1⟩ := hB g hg hg0 hgi
  set A := {t : ℝ | B < t} with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_const measurable_id
  have hsplit : ∀ ω, g (X0 ω) * e0 ω ^ 2 = g (X0 ω) * A.indicator id (e0 ω ^ 2) +
      g (X0 ω) * Aᶜ.indicator id (e0 ω ^ 2) := fun ω => by
    rw [← mul_add, Set.indicator_self_add_compl_apply, id]
  have hcb : ∀ ω, 0 ≤ g (X0 ω) * Aᶜ.indicator id (e0 ω ^ 2) ∧
      g (X0 ω) * Aᶜ.indicator id (e0 ω ^ 2) ≤ max B 0 * g (X0 ω) := fun ω => by
    have h0 := hg0 (X0 ω)
    by_cases h : e0 ω ^ 2 ∈ Aᶜ
    · rw [Set.indicator_of_mem h, id]
      have : e0 ω ^ 2 ≤ B := not_lt.mp h
      constructor
      · positivity
      · nlinarith [le_max_left B 0]
    · rw [Set.indicator_of_notMem h, mul_zero]
      exact ⟨le_rfl, mul_nonneg (le_max_right B 0) h0⟩
  have hi2 : Integrable (fun ω => g (X0 ω) * Aᶜ.indicator id (e0 ω ^ 2)) P := by
    refine Integrable.mono' (hgi.const_mul (max B 0)) ?_ (Eventually.of_forall fun ω => ?_)
    · exact (hgi.aestronglyMeasurable.mul
        ((measurable_id.indicator hAm.compl).comp (he0.pow_const 2)).aestronglyMeasurable)
    · rw [Real.norm_eq_abs, abs_of_nonneg (hcb ω).1]
      exact (hcb ω).2
  have hint : Integrable (fun ω => g (X0 ω) * e0 ω ^ 2) P := by
    simp only [hsplit]
    exact hi1.add hi2
  refine ⟨hint, ?_⟩
  simp only [hsplit]
  rw [integral_add hi1 hi2]
  have h3 : ∫ ω, g (X0 ω) * Aᶜ.indicator id (e0 ω ^ 2) ∂P ≤ max B 0 * ∫ ω, g (X0 ω) ∂P := by
    rw [← integral_const_mul]
    exact integral_mono hi2 (hgi.const_mul _) fun ω => (hcb ω).2
  linarith

/-! ### Conditioning on the regressors (the proof of (20.48)) -/

/-- Hansen, proof of Theorem 20.8, p. 741 (proof step; Fubini for independent variables): if
`U ⫫ Z` then `E[F(U, Z)] = ∫∫ F(u, z) dP_U(u) dP_Z(z)`, and `F` is integrable for the product
law. -/
theorem norm_indep_integral [IsProbabilityMeasure P] {β γ : Type*} [MeasurableSpace β]
    [MeasurableSpace γ] {U : Ω → γ} {Z : Ω → β} (hU : Measurable U) (hZ : Measurable Z)
    (hind : IndepFun U Z P) {F : γ × β → ℝ} (hF : Measurable F)
    (hFi : Integrable (fun ω => F (U ω, Z ω)) P) :
    Integrable F ((P.map U).prod (P.map Z)) ∧
      ∫ ω, F (U ω, Z ω) ∂P = ∫ z, ∫ u, F (u, z) ∂(P.map U) ∂(P.map Z) := by
  have hmap : P.map (fun ω => (U ω, Z ω)) = (P.map U).prod (P.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hZ.aemeasurable).1 hind
  have hUZ : Measurable fun ω => (U ω, Z ω) := hU.prodMk hZ
  have hint : Integrable F ((P.map U).prod (P.map Z)) := by
    rw [← hmap]
    exact (integrable_map_measure hF.aestronglyMeasurable hUZ.aemeasurable).2 hFi
  refine ⟨hint, ?_⟩
  rw [← integral_prod_symm F hint, ← hmap, integral_map hUZ.aemeasurable hF.aestronglyMeasurable]

/-- Hansen, proof of Theorem 20.8, p. 741 (proof step; `E[e | X] = 0`): if `(Xᵢ, eᵢ)` has the
law of `(X, e)`, `E[g(X)e] = 0` for every measurable `g` with `E[g(X)²] < ∞`, and `Z ⫫ (Xᵢ, eᵢ)`,
then `E[H(Xᵢ, Z)eᵢ] = 0` for `H` bounded in its first argument. -/
theorem norm_indep_mean_zero [IsProbabilityMeasure P] {β : Type*} [MeasurableSpace β]
    {X0 : Ω → S} {e0 : Ω → ℝ} (hX0 : Measurable X0) (he0 : Measurable e0)
    (hmean : ∀ g : S → ℝ, Measurable g → MemLp (fun ω => g (X0 ω)) 2 P →
      ∫ ω, g (X0 ω) * e0 ω ∂P = 0)
    {U : Ω → S × ℝ} {Z : Ω → β} (hU : Measurable U) (hZ : Measurable Z) (hind : IndepFun U Z P)
    (hlaw : P.map U = P.map fun ω => (X0 ω, e0 ω)) {H : S → β → ℝ}
    (hH : Measurable fun p : S × β => H p.1 p.2) (hb : ∀ z, ∃ C, ∀ x, |H x z| ≤ C)
    (hi : Integrable (fun ω => H (U ω).1 (Z ω) * (U ω).2) P) :
    ∫ ω, H (U ω).1 (Z ω) * (U ω).2 ∂P = 0 := by
  have hF : Measurable fun q : (S × ℝ) × β => H q.1.1 q.2 * q.1.2 :=
    (hH.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (measurable_snd.comp measurable_fst)
  refine (norm_indep_integral hU hZ hind hF hi).2.trans ?_
  refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans (integral_zero _ _)
  obtain ⟨C, hC⟩ := hb z
  have hg : Measurable fun x => H x z := hH.comp (measurable_id.prodMk measurable_const)
  have hXe : Measurable fun ω => (X0 ω, e0 ω) := hX0.prodMk he0
  change ∫ u, H u.1 z * u.2 ∂(P.map U) = 0
  have hm1 : Measurable fun u : S × ℝ => H u.1 z * u.2 :=
    (hg.comp measurable_fst).mul measurable_snd
  rw [hlaw, integral_map hXe.aemeasurable hm1.aestronglyMeasurable]
  exact hmean _ hg (MemLp.of_bound (hg.comp hX0).aestronglyMeasurable C
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC _))

/-- Hansen, proof of Theorem 20.8, p. 741 (proof step; `E[e² | X] ≤ σ̄²`): if `(Xᵢ, eᵢ)` has the
law of `(X, e)`, `E[g(X)e²] ≤ σ̄²E[g(X)]` for measurable `g ≥ 0`, and `Z ⫫ (Xᵢ, eᵢ)`, then
`E[H(Xᵢ, Z)eᵢ²] ≤ σ̄²E[H(Xᵢ, Z)]` for `H ≥ 0` bounded in its first argument. -/
theorem norm_indep_sq_le [IsProbabilityMeasure P] {β : Type*} [MeasurableSpace β]
    {X0 : Ω → S} {e0 : Ω → ℝ} (hX0 : Measurable X0) (he0 : Measurable e0) {σb : ℝ}
    (hσ : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X0 ω)) P →
      ∫ ω, g (X0 ω) * e0 ω ^ 2 ∂P ≤ σb * ∫ ω, g (X0 ω) ∂P)
    {U : Ω → S × ℝ} {Z : Ω → β} (hU : Measurable U) (hZ : Measurable Z) (hind : IndepFun U Z P)
    (hlaw : P.map U = P.map fun ω => (X0 ω, e0 ω)) {H : S → β → ℝ}
    (hH : Measurable fun p : S × β => H p.1 p.2) (hH0 : ∀ x z, 0 ≤ H x z)
    (hb : ∀ z, ∃ C, ∀ x, |H x z| ≤ C)
    (hi : Integrable (fun ω => H (U ω).1 (Z ω) * (U ω).2 ^ 2) P)
    (hi' : Integrable (fun ω => H (U ω).1 (Z ω)) P) :
    ∫ ω, H (U ω).1 (Z ω) * (U ω).2 ^ 2 ∂P ≤ σb * ∫ ω, H (U ω).1 (Z ω) ∂P := by
  have hF1 : Measurable fun q : (S × ℝ) × β => H q.1.1 q.2 * q.1.2 ^ 2 :=
    (hH.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      ((measurable_snd.comp measurable_fst).pow_const 2)
  have hF2 : Measurable fun q : (S × ℝ) × β => H q.1.1 q.2 :=
    hH.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h1 := norm_indep_integral hU hZ hind hF1 hi
  have h2 := norm_indep_integral hU hZ hind hF2 hi'
  have hXe : Measurable fun ω => (X0 ω, e0 ω) := hX0.prodMk he0
  calc ∫ ω, H (U ω).1 (Z ω) * (U ω).2 ^ 2 ∂P
      = ∫ z, ∫ u, H u.1 z * u.2 ^ 2 ∂(P.map U) ∂(P.map Z) := h1.2
    _ ≤ ∫ z, σb * ∫ u, H u.1 z ∂(P.map U) ∂(P.map Z) := by
        refine integral_mono h1.1.integral_prod_right (h2.1.integral_prod_right.const_mul σb)
          fun z => ?_
        obtain ⟨C, hC⟩ := hb z
        have hg : Measurable fun x => H x z := hH.comp (measurable_id.prodMk measurable_const)
        change ∫ u, H u.1 z * u.2 ^ 2 ∂(P.map U) ≤ σb * ∫ u, H u.1 z ∂(P.map U)
        have hm1 : Measurable fun u : S × ℝ => H u.1 z * u.2 ^ 2 :=
          (hg.comp measurable_fst).mul (measurable_snd.pow_const 2)
        have hm2 : Measurable fun u : S × ℝ => H u.1 z := hg.comp measurable_fst
        rw [hlaw, integral_map hXe.aemeasurable hm1.aestronglyMeasurable,
          integral_map hXe.aemeasurable hm2.aestronglyMeasurable]
        exact hσ _ hg (fun x => hH0 x z) (memLp_one_iff_integrable.1 (MemLp.of_bound
          (hg.comp hX0).aestronglyMeasurable C
          (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC _)))
    _ = σb * ∫ ω, H (U ω).1 (Z ω) ∂P := by rw [integral_const_mul, h2.2]

/-- Hansen, proof of Theorem 20.8, p. 741 (proof step): the first `n` observations of a random
sample of pairs split as `(Xᵢ, eᵢ)` and the remaining pairs `Z = ((X_t, e_t))_{t < n, t ≠ i}`,
which are independent, and the regressor vector `(X₀, …, X_{n−1})` is a measurable function of
`Xᵢ` and `Z`. -/
theorem norm_split_sample {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) {n : ℕ} (i : Fin n) :
    ∃ c : S → ((Finset.range n).erase i → S × ℝ) → (Fin n → S),
      Measurable (fun p : S × ((Finset.range n).erase i → S × ℝ) => c p.1 p.2) ∧
      Measurable (fun ω (t : (Finset.range n).erase i) => (X t ω, e t ω)) ∧
      IndepFun (fun ω => (X i ω, e i ω))
        (fun ω (t : (Finset.range n).erase i) => (X t ω, e t ω)) P ∧
      ∀ ω, c (X i ω) (fun t => (X t ω, e t ω)) = fun l : Fin n => X l ω := by
  set T := (Finset.range n).erase (i : ℕ) with hT
  have hmem : ∀ l : Fin n, (l : ℕ) ≠ i → (l : ℕ) ∈ T := fun l h =>
    Finset.mem_erase.2 ⟨h, Finset.mem_range.2 l.2⟩
  refine ⟨fun x z l => if h : (l : ℕ) = i then x else (z ⟨l, hmem l h⟩).1, ?_, ?_, ?_, ?_⟩
  · refine measurable_pi_iff.mpr fun l => ?_
    by_cases h : (l : ℕ) = i
    · simp only [h, ↓reduceDIte]
      exact measurable_fst
    · simp only [h, ↓reduceDIte]
      exact measurable_fst.comp ((measurable_pi_apply _).comp measurable_snd)
  · exact measurable_pi_iff.mpr fun t => hXe.measurable t
  · have hd : Disjoint ({(i : ℕ)} : Finset ℕ) T :=
      Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)
    have h := hXe.indep.indepFun_finset {(i : ℕ)} T hd hXe.measurable
    exact h.comp (φ := fun f : ({(i : ℕ)} : Finset ℕ) → S × ℝ =>
      f ⟨i, Finset.mem_singleton_self _⟩) (ψ := id) (measurable_pi_apply _) measurable_id
  · intro ω
    funext l
    by_cases h : (l : ℕ) = i
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]

/-- Hansen, proof of Theorem 20.8, p. 741 ((20.48), conditional variance): for a random sample
`(Xᵢ, eᵢ)` with `E[e | X] = 0` and `E[e² | X] ≤ σ̄²` (unconditional forms) and bounded measurable
weights `wᵢ(X₀, …, X_{n−1})`, `E[(∑ᵢ wᵢeᵢ)²] ≤ σ̄² ∑ᵢ E[wᵢ²]` (the cross terms vanish). -/
theorem norm_condVar_sum [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) (he2 : MemLp (e 0) 2 P)
    (hmean : ∀ g : S → ℝ, Measurable g → MemLp (fun ω => g (X 0 ω)) 2 P →
      ∫ ω, g (X 0 ω) * e 0 ω ∂P = 0) {σb : ℝ}
    (hσ : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X 0 ω)) P →
      ∫ ω, g (X 0 ω) * e 0 ω ^ 2 ∂P ≤ σb * ∫ ω, g (X 0 ω) ∂P)
    {n : ℕ} {w : Fin n → (Fin n → S) → ℝ} (hw : ∀ i, Measurable (w i)) {C : ℝ}
    (hC : ∀ i x, |w i x| ≤ C) :
    Integrable (fun ω => (∑ i, w i (fun j => X j ω) * e i ω) ^ 2) P ∧
      ∫ ω, (∑ i, w i (fun j => X j ω) * e i ω) ^ 2 ∂P ≤
        σb * ∑ i, ∫ ω, w i (fun j => X j ω) ^ 2 ∂P := by
  have hpr : ∀ i, Measurable fun ω => (X i ω, e i ω) := hXe.measurable
  have hX : ∀ i, Measurable (X i) := fun i => (hpr i).fst
  have he : ∀ i, Measurable (e i) := fun i => (hpr i).snd
  have hXv : Measurable fun ω (j : Fin n) => X j ω := measurable_pi_iff.mpr fun j => hX j
  have hwX : ∀ i, Measurable fun ω => w i (fun j => X j ω) := fun i => (hw i).comp hXv
  have he2i : ∀ i, MemLp (e i) 2 P := fun i => by
    have h := ((hXe.comp measurable_snd).identDistrib i).memLp_iff.2 he2
    exact h
  have hlaw : ∀ i, P.map (fun ω => (X i ω, e i ω)) = P.map fun ω => (X 0 ω, e 0 ω) :=
    fun i => (hXe.identDistrib i).map_eq
  set f : Fin n → Ω → ℝ := fun i ω => w i (fun j => X j ω) * e i ω with hf
  have hprod : ∀ i j, Integrable (fun ω => f i ω * f j ω) P := by
    intro i j
    refine Integrable.mono' (((he2i i).integrable_mul (he2i j)).norm.const_mul (C * C))
      (((hwX i).mul (he i)).mul ((hwX j).mul (he j))).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    have h1 := hC i (fun j => X j ω)
    have h2 := hC j (fun j => X j ω)
    have hC0 : 0 ≤ C := (abs_nonneg _).trans h1
    simp only [hf, Real.norm_eq_abs, abs_mul, Pi.mul_apply]
    calc |w i (fun j => X j ω)| * |e i ω| * (|w j (fun j => X j ω)| * |e j ω|)
        = (|w i (fun j => X j ω)| * |w j (fun j => X j ω)|) * (|e i ω| * |e j ω|) := by ring
      _ ≤ (C * C) * (|e i ω| * |e j ω|) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) hC0) (by positivity)
  have hsq : ∀ ω, (∑ i, f i ω) ^ 2 = ∑ i, ∑ j, f i ω * f j ω := fun ω => by
    rw [sq, Finset.sum_mul_sum]
  have hint : Integrable (fun ω => (∑ i, f i ω) ^ 2) P := by
    simp only [hsq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hprod i j
  refine ⟨hint, ?_⟩
  -- the diagonal and off-diagonal terms
  have hoff : ∀ i j, j ≠ i → ∫ ω, f i ω * f j ω ∂P = 0 := by
    intro i j hji
    obtain ⟨c, hcm, hZm, hind, hcomb⟩ := norm_split_sample hXe i
    have hjT : (j : ℕ) ∈ (Finset.range n).erase i :=
      Finset.mem_erase.2 ⟨fun h => hji (Fin.ext h), Finset.mem_range.2 j.2⟩
    have key : (fun ω => f i ω * f j ω) = fun ω =>
        (w i (c (X i ω) (fun t => (X t ω, e t ω))) * w j (c (X i ω) (fun t => (X t ω, e t ω))) *
          ((fun t : (Finset.range n).erase i => (X t ω, e t ω)) ⟨j, hjT⟩).2) * e i ω := by
      funext ω
      rw [hcomb ω]
      simp only [hf]
      ring
    rw [key]
    have hHm : Measurable fun p : S × ((Finset.range n).erase i → S × ℝ) =>
        w i (c p.1 p.2) * w j (c p.1 p.2) * (p.2 ⟨j, hjT⟩).2 :=
      (((hw i).comp hcm).mul ((hw j).comp hcm)).mul
        (measurable_snd.comp ((measurable_pi_apply _).comp measurable_snd))
    refine norm_indep_mean_zero (hX 0) (he 0) hmean (hpr i) hZm hind (hlaw i)
      (H := fun x z => w i (c x z) * w j (c x z) * (z ⟨j, hjT⟩).2) hHm (fun z => ?_) ?_
    · refine ⟨C * C * |(z ⟨j, hjT⟩).2|, fun x => ?_⟩
      have h1 := hC i (c x z)
      have h2 := hC j (c x z)
      have hC0 : 0 ≤ C := (abs_nonneg _).trans h1
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) hC0) (abs_nonneg _)
    · rw [← key]
      exact hprod i j
  have hdiag : ∀ i, ∫ ω, f i ω * f i ω ∂P ≤ σb * ∫ ω, w i (fun j => X j ω) ^ 2 ∂P := by
    intro i
    obtain ⟨c, hcm, hZm, hind, hcomb⟩ := norm_split_sample hXe i
    have key : (fun ω => f i ω * f i ω) = fun ω =>
        w i (c (X i ω) (fun t => (X t ω, e t ω))) ^ 2 * e i ω ^ 2 := by
      funext ω
      rw [hcomb ω]
      simp only [hf]
      ring
    have key2 : (fun ω => w i (fun j => X j ω) ^ 2) = fun ω =>
        w i (c (X i ω) (fun t => (X t ω, e t ω))) ^ 2 := by
      funext ω
      rw [hcomb ω]
    have hHm : Measurable fun p : S × ((Finset.range n).erase i → S × ℝ) => w i (c p.1 p.2) ^ 2 :=
      ((hw i).comp hcm).pow_const 2
    have hHb : ∀ x z, |w i (c x z) ^ 2| ≤ C ^ 2 := fun x z => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC i _) 2
    have hi' : Integrable (fun ω => w i (fun j => X j ω) ^ 2) P :=
      Integrable.of_bound ((hwX i).pow_const 2).aestronglyMeasurable (C ^ 2)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC i _) 2)
    rw [key, key2]
    refine norm_indep_sq_le (hX 0) (he 0) hσ (hpr i) hZm hind (hlaw i)
      (H := fun x z => w i (c x z) ^ 2) hHm (fun x z => sq_nonneg _)
      (fun z => ⟨C ^ 2, fun x => hHb x z⟩) ?_ ?_
    · rw [← key]
      exact hprod i i
    · rw [← key2]
      exact hi'
  change ∫ ω, (∑ i, f i ω) ^ 2 ∂P ≤ σb * ∑ i, ∫ ω, w i (fun j => X j ω) ^ 2 ∂P
  simp only [hsq]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hprod i j,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hprod i j,
    Finset.sum_eq_single i (fun j _ hji => hoff i j hji) (fun h => absurd (Finset.mem_univ i) h)]
  exact hdiag i

/-! ### The central limit theorem for (20.47) -/

/-- Hansen, (20.51)–(20.52), p. 740 (proof step; Schwarz and (20.17)): `(a′Q_K⁻¹X_K)² ≤
(a′Q_K⁻¹a)ζ_K²` almost surely. -/
theorem norm_W_sq_le {X0 : Ω → S} {b : S → k → ℝ}
    (hb2 : ∀ j, MemLp (fun x => b x j) 2 (P.map X0)) (hQ : (qXX (P.map X0) b).PosDef) {ζ : ℝ}
    (hζ : ∀ᵐ ω ∂P, zetaSq (P.map X0) b (X0 ω) ≤ ζ ^ 2) (a : k → ℝ) :
    ∀ᵐ ω ∂P, (b (X0 ω) ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a)) ^ 2 ≤
      ζ ^ 2 * (a ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a)) := by
  have hq0 : 0 ≤ a ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a) := by
    have := hQ.inv.posSemidef.dotProduct_mulVec_nonneg a
    simpa using this
  filter_upwards [hζ] with ω hω
  have h := regb_christoffel hb2 hQ (X0 ω) ((qXX (P.map X0) b)⁻¹ *ᵥ a)
  rw [← qXX_quad hb2, norm_quad_inv ((isUnit_iff_isUnit_det _).mp hQ.isUnit)] at h
  exact h.trans (mul_le_mul_of_nonneg_right hω hq0)

/-- Hansen, (20.52), p. 740 (consequences): for `a ≠ 0`, `a′Q_K⁻¹a > 0`,
`V_K ≥ σ²a′Q_K⁻¹a > 0`, and `V_K = E[(a′Q_K⁻¹X_K)²e²]`. -/
theorem norm_V_facts {X0 : Ω → S} (hX0 : Measurable X0) {e0 : Ω → ℝ} (he2 : MemLp e0 2 P)
    {b : S → k → ℝ} (hbm : Measurable b) (hb2 : ∀ j, MemLp (fun x => b x j) 2 (P.map X0))
    (hQ : (qXX (P.map X0) b).PosDef) {ζ : ℝ}
    (hζ : ∀ᵐ ω ∂P, zetaSq (P.map X0) b (X0 ω) ≤ ζ ^ 2) {σ2 : ℝ} (hσ0 : 0 < σ2)
    (hσ : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X0 ω)) P →
      σ2 * ∫ ω, g (X0 ω) ∂P ≤ ∫ ω, g (X0 ω) * e0 ω ^ 2 ∂P) {a : k → ℝ} (ha : a ≠ 0) :
    0 < a ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a) ∧
      σ2 * (a ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a)) ≤ norm_VK P X0 e0 b a ∧
      0 < norm_VK P X0 e0 b a ∧
      norm_VK P X0 e0 b a = ∫ ω, (b (X0 ω) ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a)) ^ 2 * e0 ω ^ 2 ∂P := by
  have hint := norm_integrable_entry hX0 he2 hbm hb2 hQ hζ
  have hq : 0 < a ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a) := by
    have := hQ.inv.dotProduct_mulVec_pos ha
    simpa using this
  have h52 := eq_20_52 hX0 hbm hb2 hQ hint hσ a
  exact ⟨hq, h52, lt_of_lt_of_le (mul_pos hσ0 hq) h52, norm_VK_eq hint a⟩

/-- Hansen, (20.51), p. 740 (pointwise step): if `W² ≤ Z`, `s²Z|B| < ε²`, then
`(sWe)²1{|sWe| ≥ ε} ≤ s²W²e²1{e² > B}`. -/
theorem norm_lind_pt {s W e Z B ε : ℝ} (hWZ : W ^ 2 ≤ Z) (hZ : 0 ≤ Z)
    (hsZB : s ^ 2 * Z * |B| < ε ^ 2) (hε : 0 < ε) :
    {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (s * (W * e)) ≤
      s ^ 2 * (W ^ 2 * {t : ℝ | B < t}.indicator id (e ^ 2)) := by
  by_cases hB : B < e ^ 2
  · rw [Set.indicator_of_mem (show e ^ 2 ∈ {t : ℝ | B < t} from hB), id]
    by_cases hy : ε ≤ |s * (W * e)|
    · rw [Set.indicator_of_mem (show s * (W * e) ∈ {x : ℝ | ε ≤ |x|} from hy)]
      exact le_of_eq (by ring)
    · rw [Set.indicator_of_notMem (show s * (W * e) ∉ {x : ℝ | ε ≤ |x|} from hy)]
      positivity
  · rw [Set.indicator_of_notMem (show e ^ 2 ∉ {t : ℝ | B < t} from hB), mul_zero, mul_zero]
    have hy : ¬ ε ≤ |s * (W * e)| := by
      intro hy
      have h1 : ε ^ 2 ≤ (s * (W * e)) ^ 2 := by
        rw [← sq_abs (s * (W * e))]
        exact pow_le_pow_left₀ hε.le hy 2
      have hB' : e ^ 2 ≤ |B| := (not_lt.mp hB).trans (le_abs_self B)
      have h2 : (s * (W * e)) ^ 2 ≤ s ^ 2 * Z * |B| := by
        have : (s * (W * e)) ^ 2 = s ^ 2 * (W ^ 2 * e ^ 2) := by ring
        rw [this, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
        exact mul_le_mul hWZ hB' (sq_nonneg e) hZ
      linarith
    rw [Set.indicator_of_notMem (show s * (W * e) ∉ {x : ℝ | ε ≤ |x|} from hy)]

/-- Hansen, (20.50)–(20.53), pp. 740–741: under Assumption 20.2.1–2, `ζ_K²/n → 0` and
`a_K ≠ 0`, the leading term (20.47),
`(nV_K)^{−1/2} ∑ᵢ a_K′Q_K⁻¹X_{Ki}eᵢ →d N(0, 1)`, by the Lindeberg–Feller CLT (the book's
Theorem 6.4, F4's `lindeberg_clt`) with the Lindeberg condition (20.51). -/
theorem norm_clt [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) (he2 : MemLp (e 0) 2 P)
    (hmean : ∀ g : S → ℝ, Measurable g → MemLp (fun ω => g (X 0 ω)) 2 P →
      ∫ ω, g (X 0 ω) * e 0 ω ∂P = 0)
    {b : (K : ℕ) → S → Fin K → ℝ} (hbm : ∀ K, Measurable (b K))
    (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2)
    (hui : ∀ η, 0 < η → ∃ B : ℝ, ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) →
      Integrable (fun ω => g (X 0 ω)) P →
      Integrable (fun ω => g (X 0 ω) * {t : ℝ | B < t}.indicator id (e 0 ω ^ 2)) P ∧
      ∫ ω, g (X 0 ω) * {t : ℝ | B < t}.indicator id (e 0 ω ^ 2) ∂P ≤ η * ∫ ω, g (X 0 ω) ∂P)
    {σ2 : ℝ} (hσ0 : 0 < σ2)
    (hσ : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X 0 ω)) P →
      σ2 * ∫ ω, g (X 0 ω) ∂P ≤ ∫ ω, g (X 0 ω) * e 0 ω ^ 2 ∂P)
    {Kn : ℕ → ℕ} (hζn : Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 / n) atTop (𝓝 0))
    {a : (K : ℕ) → Fin K → ℝ} (ha : ∀ᶠ n in atTop, a (Kn n) ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => ∑ i : Fin n,
      (√(n * norm_VK P (X 0) (e 0) (b (Kn n)) (a (Kn n))))⁻¹ *
        (b (Kn n) (X i ω) ⬝ᵥ ((qXX (P.map (X 0)) (b (Kn n)))⁻¹ *ᵥ a (Kn n)) * e i ω))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  set μ := P.map (X 0) with hμ
  have hpr : ∀ i, Measurable fun ω => (X i ω, e i ω) := hXe.measurable
  have hX0 : Measurable (X 0) := (hpr 0).fst
  have he0 : Measurable (e 0) := (hpr 0).snd
  set V : ℕ → ℝ := fun n => norm_VK P (X 0) (e 0) (b (Kn n)) (a (Kn n)) with hV
  set q : ℕ → ℝ := fun n => a (Kn n) ⬝ᵥ ((qXX μ (b (Kn n)))⁻¹ *ᵥ a (Kn n)) with hq
  set c : (n : ℕ) → Fin (Kn n) → ℝ := fun n => (qXX μ (b (Kn n)))⁻¹ *ᵥ a (Kn n) with hc
  set s : ℕ → ℝ := fun n => (√(n * V n))⁻¹ with hs
  set φ : (n : ℕ) → S × ℝ → ℝ := fun n p => s n * (b (Kn n) p.1 ⬝ᵥ c n * p.2) with hφ
  have hWm : ∀ n, Measurable fun x => b (Kn n) x ⬝ᵥ c n := fun n => asy_measurable_dot (hbm _) _
  have hφm : ∀ n, Measurable (φ n) := fun n =>
    measurable_const.mul (((hWm n).comp measurable_fst).mul measurable_snd)
  have hid : ∀ n (k : ℕ), IdentDistrib (fun ω => φ n (X k ω, e k ω))
      (fun ω => φ n (X 0 ω, e 0 ω)) P P := fun n k => (hXe.identDistrib k).comp (hφm n)
  have hq0 : ∀ n, 0 ≤ q n := fun n => by
    have := (hQ (Kn n)).inv.posSemidef.dotProduct_mulVec_nonneg (a (Kn n))
    simpa using this
  have hWb := fun n => norm_W_sq_le (hb2 (Kn n)) (hQ (Kn n)) (hζ (Kn n)) (a (Kn n))
  have hL20 : ∀ n, MemLp (fun ω => φ n (X 0 ω, e 0 ω)) 2 P := fun n => by
    refine (he2.const_mul (|s n| * √(ζ (Kn n) ^ 2 * q n))).of_le
      ((hφm n).comp (hX0.prodMk he0)).aestronglyMeasurable ?_
    filter_upwards [hWb n] with ω hω
    simp only [hφ, Real.norm_eq_abs, abs_mul]
    have h1 : |b (Kn n) (X 0 ω) ⬝ᵥ c n| ≤ √(ζ (Kn n) ^ 2 * q n) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hω
    rw [abs_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc |s n| * (|b (Kn n) (X 0 ω) ⬝ᵥ c n| * |e 0 ω|)
        ≤ |s n| * (√(ζ (Kn n) ^ 2 * q n) * |e 0 ω|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
            (abs_nonneg _)
      _ = |s n| * √(ζ (Kn n) ^ 2 * q n) * |e 0 ω| := by ring
  have hL2 : ∀ n (k : ℕ), MemLp (fun ω => φ n (X k ω, e k ω)) 2 P := fun n k =>
    (hid n k).memLp_iff.2 (hL20 n)
  have hmean0 : ∀ n, ∫ ω, φ n (X 0 ω, e 0 ω) ∂P = 0 := fun n => by
    simp only [hφ]
    rw [integral_const_mul,
      hmean _ (hWm n) (asy_memLp_comp hX0 (hWm n) (lp_memLp_dot (hb2 _) _)), mul_zero]
  -- eventually `n > 0` and `a_K ≠ 0`, so `V_K ≥ σ²q > 0`
  have hev : ∀ᶠ n in atTop, 0 < n ∧ 0 < q n ∧ σ2 * q n ≤ V n ∧ 0 < V n ∧
      V n = ∫ ω, (b (Kn n) (X 0 ω) ⬝ᵥ c n) ^ 2 * e 0 ω ^ 2 ∂P := by
    filter_upwards [eventually_gt_atTop 0, ha] with n hn han
    exact ⟨hn, norm_V_facts hX0 he2 (hbm _) (hb2 _) (hQ _) (hζ (Kn n)) hσ0 hσ han⟩
  have hs2 : ∀ n, 0 < n → 0 < V n → s n ^ 2 = (n * V n)⁻¹ := fun n hn hVn => by
    rw [hs, inv_pow, Real.sq_sqrt (by positivity)]
  suffices h : TendstoInDistribution (fun (n : ℕ) ω => ∑ i : Fin n, φ n (X i ω, e i ω)) atTop
      id (fun _ => P) (gaussianReal 0 (1 : ℝ).toNNReal) by
    simpa only [Real.toNNReal_one] using h
  refine lindeberg_clt (P := fun _ => P) (X := fun n (i : Fin n) ω => φ n (X i ω, e i ω))
    (fun n i => (hφm n).comp (hpr i)) (fun n => ?_) (fun n i => hL2 n i)
    (fun n i => by rw [(hid n i).integral_eq]; exact hmean0 n) ?_ ?_
  · exact (hXe.indep.precomp (g := fun k : Fin n => (k : ℕ)) Fin.val_injective).comp
      (fun _ => φ n) (fun _ => hφm n)
  · -- the variances sum to one
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hevn
    obtain ⟨hn, -, -, hVn, hVeq⟩ := hevn
    have hterm : ∀ i : Fin n, ∫ ω, φ n (X i ω, e i ω) ^ 2 ∂P =
        ∫ ω, φ n (X 0 ω, e 0 ω) ^ 2 ∂P := fun i =>
      ((hid n i).comp (measurable_id.pow_const 2)).integral_eq
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e1 : ∀ ω, φ n (X 0 ω, e 0 ω) ^ 2 =
        s n ^ 2 * ((b (Kn n) (X 0 ω) ⬝ᵥ c n) ^ 2 * e 0 ω ^ 2) := fun ω => by
      simp only [hφ]; ring
    simp only [e1]
    rw [integral_const_mul, ← hVeq, hs2 n hn hVn]
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    field_simp
  · -- the Lindeberg condition (20.51)
    intro ε hε
    rw [tendsto_order]
    refine ⟨fun a' ha' => Eventually.of_forall fun n => lt_of_lt_of_le ha'
      (Finset.sum_nonneg fun i _ => integral_nonneg fun ω =>
        Set.indicator_nonneg (fun z _ => sq_nonneg z) _), fun a' ha' => ?_⟩
    obtain ⟨B, hB⟩ := hui (σ2 * a' / 2) (by positivity)
    have hsmall : ∀ᶠ n in atTop, ζ (Kn n) ^ 2 / n * |B| < σ2 * ε ^ 2 := by
      have := (hζn.mul_const |B|).eventually (gt_mem_nhds (show (0 : ℝ) * |B| < σ2 * ε ^ 2 by
        rw [zero_mul]; positivity))
      exact this
    filter_upwards [hev, hsmall] with n hevn hsm
    obtain ⟨hn, hqn, hσq, hVn, hVeq⟩ := hevn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hterm : ∀ i : Fin n, ∫ ω, {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2)
        (φ n (X i ω, e i ω)) ∂P =
        ∫ ω, {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (φ n (X 0 ω, e 0 ω)) ∂P := fun i =>
      ((hid n i).comp ((measurable_id.pow_const 2).indicator
        (measurableSet_le measurable_const continuous_abs.measurable))).integral_eq
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- the test function `g = (a′Q⁻¹X_K)²`
    set g : S → ℝ := fun x => (b (Kn n) x ⬝ᵥ c n) ^ 2 with hg
    have hgm : Measurable g := (hWm n).pow_const 2
    obtain ⟨hgi, hgE⟩ := norm_integral_W_sq hX0 (hbm (Kn n)) (hb2 _) (hQ _) (a (Kn n))
    obtain ⟨hBi, hBle⟩ := hB g hgm (fun x => sq_nonneg _) hgi
    have hsZB : s n ^ 2 * (ζ (Kn n) ^ 2 * q n) * |B| < ε ^ 2 := by
      rw [hs2 n hn hVn]
      have h1 : q n / V n ≤ 1 / σ2 := by
        rw [div_le_div_iff₀ hVn hσ0]; linarith
      have h2 : (n * V n)⁻¹ * (ζ (Kn n) ^ 2 * q n) * |B| =
          ζ (Kn n) ^ 2 / n * |B| * (q n / V n) := by
        field_simp
      rw [h2]
      calc ζ (Kn n) ^ 2 / n * |B| * (q n / V n) ≤ ζ (Kn n) ^ 2 / n * |B| * (1 / σ2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ < σ2 * ε ^ 2 * (1 / σ2) := by
            exact mul_lt_mul_of_pos_right hsm (by positivity)
        _ = ε ^ 2 := by field_simp
    have hpt : ∀ᵐ ω ∂P, {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (φ n (X 0 ω, e 0 ω)) ≤
        s n ^ 2 * (g (X 0 ω) * {t : ℝ | B < t}.indicator id (e 0 ω ^ 2)) := by
      filter_upwards [hWb n] with ω hω
      exact norm_lind_pt hω (mul_nonneg (sq_nonneg _) (hq0 n)) hsZB hε
    have hLint : Integrable (fun ω => {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2)
        (φ n (X 0 ω, e 0 ω))) P := by
      refine (hL20 n).integrable_sq.mono' ?_ (Eventually.of_forall fun ω => ?_)
      · exact (((measurable_id.pow_const 2).indicator (measurableSet_le measurable_const
          continuous_abs.measurable)).comp ((hφm n).comp (hX0.prodMk he0))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun z _ => sq_nonneg z) _)]
        by_cases h : φ n (X 0 ω, e 0 ω) ∈ {x : ℝ | ε ≤ |x|}
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h]; exact sq_nonneg _
    have hmono := integral_mono_ae hLint (hBi.const_mul (s n ^ 2)) hpt
    rw [integral_const_mul] at hmono
    rw [hgE] at hBle
    have hfin : (n : ℝ) * (s n ^ 2 * (σ2 * a' / 2 * q n)) ≤ a' / 2 := by
      rw [hs2 n hn hVn]
      have : (n : ℝ) * ((n * V n)⁻¹ * (σ2 * a' / 2 * q n)) = a' / 2 * (σ2 * q n / V n) := by
        field_simp
      rw [this]
      have h3 : σ2 * q n / V n ≤ 1 := by rw [div_le_one hVn]; exact hσq
      nlinarith
    calc (n : ℝ) * ∫ ω, {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (φ n (X 0 ω, e 0 ω)) ∂P
        ≤ n * (s n ^ 2 * (σ2 * a' / 2 * q n)) := by
          refine mul_le_mul_of_nonneg_left (hmono.trans ?_) hn'.le
          exact mul_le_mul_of_nonneg_left hBle (sq_nonneg _)
      _ ≤ a' / 2 := hfin
      _ < a' := by linarith

/-! ### The remainder (20.48) -/

/-- Hansen, §20.10, p. 719: the design matrix `Q̂_K = n⁻¹∑ⱼX_K(xⱼ)X_K(xⱼ)′` as a function of the
regressor values `x = (x₀, …, x_{n−1})`. -/
noncomputable def norm_qHatv (b : S → k → ℝ) (n : ℕ) (x : Fin n → S) : Matrix k k ℝ :=
  (n : ℝ)⁻¹ • ∑ j, vecMulVec (b (x j)) (b (x j))

omit [MeasurableSpace Ω] [MeasurableSpace S] [DecidableEq k] in
/-- `Q̂_K` is `norm_qHatv` at the sample regressors. -/
theorem norm_qHat_eq (b : S → k → ℝ) (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) :
    asy_qHat b X n ω = norm_qHatv b n (fun j => X j ω) := by
  simp only [asy_qHat, asy_sampleGram, norm_qHatv]
  rw [← Fin.sum_univ_eq_sum_range (fun i => vecMulVec (b (X i ω)) (b (X i ω))) n]

omit [MeasurableSpace S] [DecidableEq k] in
/-- Hansen, (20.18), p. 719: `Q_K^{−1/2}Q̂_KQ_K^{−1/2} = n⁻¹∑ⱼX̃ⱼX̃ⱼ′` with
`X̃ⱼ = Q_K^{−1/2}X_K(xⱼ)` (for any symmetric `R` in place of `Q_K^{−1/2}`). -/
theorem norm_qTv_eq {R : Matrix k k ℝ} (hRt : Rᵀ = R) (b : S → k → ℝ) (n : ℕ)
    (x : Fin n → S) : R * norm_qHatv b n x * R =
      (n : ℝ)⁻¹ • ∑ j, vecMulVec (R *ᵥ b (x j)) (R *ᵥ b (x j)) := by
  simp only [norm_qHatv, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul,
    mul_vecMulVec, vecMulVec_mul]
  simp only [← mulVec_transpose, hRt]

omit [MeasurableSpace S] in
/-- Hansen, proof of Theorem 20.8, p. 741 (proof step): for nonsingular `R`,
`Q̂⁻¹ = R(RQ̂R)⁻¹R` (no condition on `Q̂`, with Mathlib's inverse). -/
theorem norm_inv_sandwich {R : Matrix k k ℝ} (hR : IsUnit R.det) (A : Matrix k k ℝ) :
    A⁻¹ = R * (R * A * R)⁻¹ * R := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv _ hR, Matrix.one_mul, Matrix.mul_assoc, nonsing_inv_mul _ hR, Matrix.mul_one]

omit [MeasurableSpace S] in
/-- Hansen, proof of Theorem 20.8, p. 741 (deterministic core of (20.48)): if
`M = n⁻¹∑ⱼzⱼzⱼ′` has `‖M − I‖ ≤ η ≤ 1/2`, then
`∑ᵢ(u′(M⁻¹ − I)zᵢ)² = n·g′Mg ≤ n(1 + η)(η/(1 − η))²u′u ≤ 6nη²u′u` with `g = (M⁻¹ − I)u`
(the book's `‖I − Q̃_K‖‖Q̃_K⁻¹ − I‖` bound). -/
theorem norm_det_bound {n : ℕ} (z : Fin n → k → ℝ) {η : ℝ} (hη : η ≤ 1 / 2)
    (hM : snorm ((n : ℝ)⁻¹ • ∑ j, vecMulVec (z j) (z j) - 1) ≤ η) (u : k → ℝ) :
    ∑ i, (u ⬝ᵥ ((((n : ℝ)⁻¹ • ∑ j, vecMulVec (z j) (z j))⁻¹ - 1) *ᵥ z i)) ^ 2 ≤
      6 * n * η ^ 2 * (u ⬝ᵥ u) := by
  set M := (n : ℝ)⁻¹ • ∑ j, vecMulVec (z j) (z j) with hMdef
  set G := M⁻¹ - 1 with hG
  have hη0 : 0 ≤ η := (asy_snorm_nonneg _).trans hM
  have hMt : Mᵀ = M := by
    simp only [hMdef, transpose_smul, transpose_sum, transpose_vecMulVec]
  have hGt : Gᵀ = G := by
    rw [hG, transpose_sub, transpose_nonsing_inv, hMt, transpose_one]
  obtain ⟨-, -, -, hGn⟩ := asy_inv_bound hM (by linarith)
  set g := G *ᵥ u with hg
  have h1 : ∀ i, u ⬝ᵥ (G *ᵥ z i) = g ⬝ᵥ z i := fun i => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hGt]
  have hMg : M *ᵥ g = (n : ℝ)⁻¹ • ∑ j, (z j ⬝ᵥ g) • z j := by
    simp only [hMdef, smul_mulVec, sum_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
  have h2 : ∑ i, (g ⬝ᵥ z i) ^ 2 = n * (g ⬝ᵥ (M *ᵥ g)) := by
    rw [hMg, dotProduct_smul, dotProduct_sum, smul_eq_mul, ← mul_assoc]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne'), one_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm (z i) g, sq]
  have hMgn : vnorm (M *ᵥ g) ≤ (1 + η) * vnorm g := by
    have e : M *ᵥ g = g + (M - 1) *ᵥ g := by rw [sub_mulVec, one_mulVec]; abel
    rw [e]
    calc vnorm (g + (M - 1) *ᵥ g) ≤ vnorm g + vnorm ((M - 1) *ᵥ g) :=
          (norms_vnorm_norm_axioms 1 _ _).2.1
      _ ≤ vnorm g + snorm (M - 1) * vnorm g := by
          have := asy_vnorm_mulVec_le (M - 1) g; linarith
      _ ≤ vnorm g + η * vnorm g := by
          have := (norms_vnorm_sq g).2; nlinarith
      _ = (1 + η) * vnorm g := by ring
  have h3 : g ⬝ᵥ (M *ᵥ g) ≤ (1 + η) * vnorm g ^ 2 := by
    have := eq_B_12 g (M *ᵥ g)
    have hg0 := (norms_vnorm_sq g).2
    calc g ⬝ᵥ (M *ᵥ g) ≤ |g ⬝ᵥ (M *ᵥ g)| := le_abs_self _
      _ ≤ vnorm g * vnorm (M *ᵥ g) := this
      _ ≤ vnorm g * ((1 + η) * vnorm g) := mul_le_mul_of_nonneg_left hMgn hg0
      _ = (1 + η) * vnorm g ^ 2 := by ring
  have h4 : vnorm g ≤ η / (1 - η) * vnorm u :=
    (asy_vnorm_mulVec_le G u).trans (mul_le_mul_of_nonneg_right hGn (norms_vnorm_sq u).2)
  have hu2 := (norms_vnorm_sq u).1
  have hg0 := (norms_vnorm_sq g).2
  have h5 : vnorm g ^ 2 ≤ (η / (1 - η)) ^ 2 * vnorm u ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hg0 h4 2
  have h6 : (1 + η) * (η / (1 - η)) ^ 2 ≤ 6 * η ^ 2 := by
    have h1η : 0 < 1 - η := by linarith
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hq : 0 ≤ 6 * (1 - η) ^ 2 - (1 + η) := by
      have := mul_pos (show (0 : ℝ) < 2 - 3 * η by linarith) (show (0 : ℝ) < 3 - 2 * η by linarith)
      nlinarith
    nlinarith [mul_nonneg (sq_nonneg η) hq]
  simp only [h1]
  rw [h2, ← hu2]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hvu := sq_nonneg (vnorm u)
  calc (n : ℝ) * (g ⬝ᵥ (M *ᵥ g)) ≤ n * ((1 + η) * vnorm g ^ 2) :=
        mul_le_mul_of_nonneg_left h3 hn0
    _ ≤ n * ((1 + η) * ((η / (1 - η)) ^ 2 * vnorm u ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (by linarith)) hn0
    _ = n * ((1 + η) * (η / (1 - η)) ^ 2) * vnorm u ^ 2 := by ring
    _ ≤ n * (6 * η ^ 2) * vnorm u ^ 2 := by gcongr
    _ = 6 * n * η ^ 2 * vnorm u ^ 2 := by ring

/-- Hansen, proof of Theorem 20.8, p. 741 (proof step; truncation and Chebyshev): if `dₙ →p 0`
and, for every small `η`, eventually `Tₙ` agrees with some `T′` on `|dₙ| ≤ η` where
`E[T′²] ≤ Cη²`, then `Tₙ →p 0`. -/
theorem norm_tendstoInMeasure_of_trunc [IsProbabilityMeasure P] {d T : ℕ → Ω → ℝ}
    (hd : TendstoInMeasure P d atTop 0) {C : ℝ}
    (htr : ∀ η, 0 < η → η ≤ 1 / 2 → ∀ᶠ n in atTop, ∃ T' : Ω → ℝ,
      (∀ ω, |d n ω| ≤ η → T n ω = T' ω) ∧ Integrable (fun ω => T' ω ^ 2) P ∧
        ∫ ω, T' ω ^ 2 ∂P ≤ C * η ^ 2) :
    TendstoInMeasure P T atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hd ⊢
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set η := min (1 / 2) (ε * √(δ / (2 * (|C| + 1)))) with hηdef
  have hr : 0 < √(δ / (2 * (|C| + 1))) := Real.sqrt_pos.2 (by positivity)
  have hη : 0 < η := lt_min (by norm_num) (mul_pos hε hr)
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have hηε : η ≤ ε * √(δ / (2 * (|C| + 1))) := min_le_right _ _
  have hCη : C * η ^ 2 / ε ^ 2 < δ / 2 := by
    have h1 : η ^ 2 ≤ ε ^ 2 * (δ / (2 * (|C| + 1))) := by
      calc η ^ 2 ≤ (ε * √(δ / (2 * (|C| + 1)))) ^ 2 := pow_le_pow_left₀ hη.le hηε 2
        _ = ε ^ 2 * (δ / (2 * (|C| + 1))) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h2 : C * η ^ 2 ≤ |C| * (ε ^ 2 * (δ / (2 * (|C| + 1)))) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg η)).trans
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg C))
    rw [div_lt_iff₀ (by positivity)]
    have h3 : |C| * (ε ^ 2 * (δ / (2 * (|C| + 1)))) < δ / 2 * ε ^ 2 := by
      rw [show |C| * (ε ^ 2 * (δ / (2 * (|C| + 1)))) = δ / 2 * ε ^ 2 * (|C| / (|C| + 1)) by
        field_simp]
      have : |C| / (|C| + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have hp : 0 < δ / 2 * ε ^ 2 := by positivity
      nlinarith
    linarith
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 (hd η hη) (δ / 2) (by positivity)
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 (htr η hη hη2)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  obtain ⟨T', hTT', hTi, hTb⟩ := hN2 n (le_of_max_le_right hn)
  have hd1 := hN1 n (le_of_max_le_left hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd1 ⊢
  have hsub : {ω | ε ≤ ‖T n ω - (0 : Ω → ℝ) ω‖} ⊆
      {ω | η ≤ ‖d n ω - (0 : Ω → ℝ) ω‖} ∪ {ω | ε ^ 2 ≤ T' ω ^ 2} := by
    intro ω hω
    have hω' : ε ≤ |T n ω| := by simpa using hω
    by_cases h : η ≤ |d n ω|
    · exact Or.inl (by simpa using h)
    · refine Or.inr ?_
      have hT := hTT' ω (not_le.mp h).le
      rw [hT] at hω'
      change ε ^ 2 ≤ T' ω ^ 2
      rw [← sq_abs (T' ω)]
      exact pow_le_pow_left₀ hε.le hω' 2
  have hcheb : ε ^ 2 * P.real {ω | ε ^ 2 ≤ T' ω ^ 2} ≤ ∫ ω, T' ω ^ 2 ∂P :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _) hTi _
  have hc2 : P.real {ω | ε ^ 2 ≤ T' ω ^ 2} < δ / 2 := by
    have hε2 : 0 < ε ^ 2 := by positivity
    have : P.real {ω | ε ^ 2 ≤ T' ω ^ 2} ≤ C * η ^ 2 / ε ^ 2 := by
      rw [le_div_iff₀ hε2, mul_comm]; exact hcheb.trans hTb
    linarith
  calc P.real {ω | ε ≤ ‖T n ω - (0 : Ω → ℝ) ω‖}
      ≤ P.real ({ω | η ≤ ‖d n ω - (0 : Ω → ℝ) ω‖} ∪ {ω | ε ^ 2 ≤ T' ω ^ 2}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ P.real {ω | η ≤ ‖d n ω - (0 : Ω → ℝ) ω‖} + P.real {ω | ε ^ 2 ≤ T' ω ^ 2} :=
        measureReal_union_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add hd1 hc2
    _ = δ := by ring

omit [MeasurableSpace S] [DecidableEq k] in
/-- Measurability of `x ↦ M(x)v(x)`. -/
theorem norm_measurable_mulVec' {β : Type*} [MeasurableSpace β] {M : β → Matrix k k ℝ}
    (hM : Measurable M) {v : β → k → ℝ} (hv : Measurable v) :
    Measurable fun x => M x *ᵥ v x :=
  measurable_pi_iff.mpr fun j => by
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun l _ => hM.eval_matrix.mul ((measurable_pi_apply l).comp hv)

omit [MeasurableSpace S] [DecidableEq k] in
/-- Measurability of `x ↦ u′v(x)`. -/
theorem norm_measurable_dot_const {β : Type*} [MeasurableSpace β] (u : k → ℝ)
    {v : β → k → ℝ} (hv : Measurable v) : Measurable fun x => u ⬝ᵥ v x := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun l _ => measurable_const.mul ((measurable_pi_apply l).comp hv)

omit [Fintype k] [DecidableEq k] in
/-- Measurability of `x ↦ Q̂_K(x)`. -/
theorem norm_measurable_qHatv {b : S → k → ℝ} (hb : Measurable b) (n : ℕ) :
    Measurable (norm_qHatv b n) := by
  refine Matrix.measurable_iff.2 fun i j => ?_
  simp only [norm_qHatv, Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, smul_eq_mul]
  exact measurable_const.mul (Finset.measurable_sum _ fun l _ =>
    (((measurable_pi_apply i).comp hb).comp (measurable_pi_apply l)).mul
      (((measurable_pi_apply j).comp hb).comp (measurable_pi_apply l)))

omit [MeasurableSpace Ω] in
/-- Hansen, proof of Theorem 20.8, p. 741 (algebra of (20.48)): with `R = Q_K^{−1/2}`,
`a′(Q̂_K⁻¹ − Q_K⁻¹)n⁻¹∑ᵢX_{Ki}eᵢ = n⁻¹∑ᵢ (Ra)′(Q̃_K⁻¹ − I)(RX_{Ki}) eᵢ`. -/
theorem norm_48_identity {μ : Measure S} {b : S → k → ℝ} {R : Matrix k k ℝ} (hRt : Rᵀ = R)
    (hRR : R * R = (qXX μ b)⁻¹) (hRu : IsUnit R.det) (X : ℕ → Ω → S) (e : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (a : k → ℝ) :
    a ⬝ᵥ (((asy_qHat b X n ω)⁻¹ - (qXX μ b)⁻¹) *ᵥ
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, e i ω • b (X i ω))) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (R *ᵥ a) ⬝ᵥ
        (((R * norm_qHatv b n (fun j => X j ω) * R)⁻¹ - 1) *ᵥ (R *ᵥ b (X i ω))) * e i ω := by
  rw [norm_qHat_eq, norm_inv_sandwich hRu (norm_qHatv b n _), ← hRR]
  set G := (R * norm_qHatv b n (fun j => X j ω) * R)⁻¹
  have h1 : R * G * R - R * R = R * (G - 1) * R := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [h1, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hRt]
  simp only [mulVec_smul, mulVec_sum, dotProduct_smul, dotProduct_sum, smul_eq_mul]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun i => e i ω * ((R *ᵥ a) ⬝ᵥ ((G - 1) *ᵥ (R *ᵥ b (X i ω)))))
    n]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Hansen, proof of Theorem 20.8, p. 741: the term (20.48),
`(n/V_K)^{1/2}a_K′(Q̂_K⁻¹ − Q_K⁻¹)n⁻¹∑ᵢX_{Ki}eᵢ →p 0`, given `‖Q̃_K − I_K‖ →p 0` (Theorem 20.4).
Conditionally on the regressors its second moment is at most
`σ̄²(a′Q_K⁻¹a/V_K)‖I − Q̃_K‖‖Q̃_K⁻¹ − I‖`-type bounds; here, on `‖Q̃_K − I_K‖ ≤ η`, at most
`6σ̄²η²/σ²` (`norm_condVar_sum`, `norm_det_bound`, (20.52)). -/
theorem norm_term_48 [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) (he2 : MemLp (e 0) 2 P)
    (hmean : ∀ g : S → ℝ, Measurable g → MemLp (fun ω => g (X 0 ω)) 2 P →
      ∫ ω, g (X 0 ω) * e 0 ω ∂P = 0) {σb : ℝ} (hσb0 : 0 ≤ σb)
    (hσb : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X 0 ω)) P →
      ∫ ω, g (X 0 ω) * e 0 ω ^ 2 ∂P ≤ σb * ∫ ω, g (X 0 ω) ∂P)
    {b : (K : ℕ) → S → Fin K → ℝ} (hbm : ∀ K, Measurable (b K))
    (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2) {σ2 : ℝ} (hσ0 : 0 < σ2)
    (hσ : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X 0 ω)) P →
      σ2 * ∫ ω, g (X 0 ω) ∂P ≤ ∫ ω, g (X 0 ω) * e 0 ω ^ 2 ∂P) {Kn : ℕ → ℕ}
    (hQt : TendstoInMeasure P
      (fun n ω => snorm (asy_qTilde (P.map (X 0)) (b (Kn n)) X n ω - 1)) atTop 0)
    {a : (K : ℕ) → Fin K → ℝ} (ha : ∀ᶠ n in atTop, a (Kn n) ≠ 0) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      √(n : ℝ) / √(norm_VK P (X 0) (e 0) (b (Kn n)) (a (Kn n))) *
        (a (Kn n) ⬝ᵥ (((asy_qHat (b (Kn n)) X n ω)⁻¹ - (qXX (P.map (X 0)) (b (Kn n)))⁻¹) *ᵥ
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, e i ω • b (Kn n) (X i ω))))) atTop 0 := by
  set μ := P.map (X 0) with hμ
  have hpr := hXe.measurable
  have hX : ∀ i, Measurable (X i) := fun i => (hpr i).fst
  have hX0 := hX 0
  refine norm_tendstoInMeasure_of_trunc hQt (C := σb * (6 / σ2)) fun η hη hη2 => ?_
  filter_upwards [eventually_gt_atTop 0, ha] with n hn han
  obtain ⟨hqpos, hσq, hVpos, -⟩ :=
    norm_V_facts hX0 he2 (hbm _) (hb2 _) (hQ _) (hζ (Kn n)) hσ0 hσ han
  obtain ⟨hRt, hRR, -, hRu⟩ := asy_qInvSqrt_props (hQ (Kn n))
  set V := norm_VK P (X 0) (e 0) (b (Kn n)) (a (Kn n)) with hV
  set q := a (Kn n) ⬝ᵥ ((qXX μ (b (Kn n)))⁻¹ *ᵥ a (Kn n)) with hq
  set R := asy_qInvSqrt μ (b (Kn n)) with hR
  set u := R *ᵥ a (Kn n) with hu
  have huu : u ⬝ᵥ u = q := by
    rw [hu, dotProduct_mulVec, ← mulVec_transpose, hRt, mulVec_mulVec, hRR, dotProduct_comm]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set Mv : (Fin n → S) → Matrix (Fin (Kn n)) (Fin (Kn n)) ℝ :=
    fun x => R * norm_qHatv (b (Kn n)) n x * R with hMv
  have hMvm : Measurable Mv := by
    have hc : Continuous fun M : Matrix (Fin (Kn n)) (Fin (Kn n)) ℝ => R * M * R :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    exact hc.measurable.comp (norm_measurable_qHatv (hbm (Kn n)) n)
  set A : Set (Fin n → S) := {x | snorm (Mv x - 1) ≤ η} with hA
  have hAm : MeasurableSet A :=
    measurableSet_le ((norm_continuous_snorm.comp
      (continuous_id.sub continuous_const)).measurable.comp hMvm) measurable_const
  set z : (Fin n → S) → Fin n → Fin (Kn n) → ℝ := fun x i => R *ᵥ b (Kn n) (x i) with hz
  set t : Fin n → (Fin n → S) → ℝ := fun i x => u ⬝ᵥ (((Mv x)⁻¹ - 1) *ᵥ z x i) with ht
  have htm : ∀ i, Measurable (t i) := fun i =>
    norm_measurable_dot_const u (norm_measurable_mulVec'
      ((continuous_id.sub continuous_const).measurable.comp (norm_measurable_inv.comp hMvm))
      ((asy_measurable_mulVec (hbm (Kn n)) R).comp (measurable_pi_apply i)))
  set s := (√(n * V))⁻¹ with hs
  have hs0 : 0 ≤ s := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hs2 : s ^ 2 = (n * V)⁻¹ := by rw [hs, inv_pow, Real.sq_sqrt (by positivity)]
  set w : Fin n → (Fin n → S) → ℝ := fun i => A.indicator fun x => s * t i x with hw
  have hwm : ∀ i, Measurable (w i) := fun i => (measurable_const.mul (htm i)).indicator hAm
  have hwA : ∀ i x, x ∈ A → w i x = s * t i x := fun i x hx => Set.indicator_of_mem hx _
  have hwN : ∀ i x, x ∉ A → w i x = 0 := fun i x hx => Set.indicator_of_notMem hx _
  -- the deterministic bound on `A`
  have hdet : ∀ x ∈ A, ∑ i, t i x ^ 2 ≤ 6 * n * η ^ 2 * q := fun x hx => by
    have hM : snorm ((n : ℝ)⁻¹ • ∑ j, vecMulVec (z x j) (z x j) - 1) ≤ η := by
      rw [← norm_qTv_eq hRt]; exact hx
    have h := norm_det_bound (z x) hη2 hM u
    rw [← norm_qTv_eq hRt, huu] at h
    exact h
  set Cw := s * √(6 * n * η ^ 2 * q) with hCw
  have hwC : ∀ i x, |w i x| ≤ Cw := fun i x => by
    by_cases hx : x ∈ A
    · rw [hwA i x hx, abs_mul, abs_of_nonneg hs0]
      refine mul_le_mul_of_nonneg_left ?_ hs0
      refine Real.abs_le_sqrt ?_
      exact (Finset.single_le_sum (f := fun i => t i x ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ i)).trans (hdet x hx)
    · rw [hwN i x hx, abs_zero]
      exact mul_nonneg hs0 (Real.sqrt_nonneg _)
  have hsum : ∀ x, ∑ i, w i x ^ 2 ≤ 6 / σ2 * η ^ 2 := fun x => by
    by_cases hx : x ∈ A
    · simp only [hwA _ x hx, mul_pow, ← Finset.mul_sum]
      rw [hs2]
      have h1 := hdet x hx
      have h2 : q / V ≤ 1 / σ2 := by rw [div_le_div_iff₀ hVpos hσ0]; linarith
      calc (n * V)⁻¹ * ∑ i, t i x ^ 2 ≤ (n * V)⁻¹ * (6 * n * η ^ 2 * q) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 6 * η ^ 2 * (q / V) := by field_simp
        _ ≤ 6 * η ^ 2 * (1 / σ2) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 6 / σ2 * η ^ 2 := by ring
    · simp only [hwN _ x hx]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      positivity
  obtain ⟨hTi, hTb⟩ := norm_condVar_sum hXe he2 hmean hσb hwm hwC
  have hXv : Measurable fun ω (j : Fin n) => X j ω := measurable_pi_iff.mpr fun j => hX j
  have hwi : ∀ i, Integrable (fun ω => w i (fun j => X j ω) ^ 2) P := fun i =>
    Integrable.of_bound (((hwm i).comp hXv).pow_const 2).aestronglyMeasurable (Cw ^ 2)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hwC i _) 2)
  refine ⟨fun ω => ∑ i, w i (fun j => X j ω) * e i ω, fun ω hω => ?_, hTi, ?_⟩
  · -- on `‖Q̃_K − I_K‖ ≤ η` the term equals the truncated sum
    have hmem : (fun j : Fin n => X j ω) ∈ A := by
      change snorm (Mv (fun j => X j ω) - 1) ≤ η
      have : asy_qTilde μ (b (Kn n)) X n ω = Mv (fun j => X j ω) := by
        simp only [hMv, asy_qTilde, norm_qHat_eq, hR]
      rw [← this]
      rwa [abs_of_nonneg (asy_snorm_nonneg _)] at hω
    rw [norm_48_identity hRt hRR hRu X e n ω (a (Kn n))]
    simp only [hwA _ _ hmem]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsc : √(n : ℝ) / √V * (n : ℝ)⁻¹ = s := by
      rw [hs, Real.sqrt_mul hn'.le]
      have h1 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
      have h2 : 0 < √V := Real.sqrt_pos.2 hVpos
      have h3 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
      calc √(n : ℝ) / √V * (n : ℝ)⁻¹ = √(n : ℝ) / √V * (√(n : ℝ) * √(n : ℝ))⁻¹ := by rw [h3]
        _ = (√(n : ℝ) * √V)⁻¹ := by field_simp
    rw [← hsc]
    ring
  · -- the second moment
    refine hTb.trans ?_
    rw [← integral_finsetSum _ fun i _ => hwi i, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hσb0
    calc ∫ ω, ∑ i, w i (fun j => X j ω) ^ 2 ∂P ≤ ∫ _ω, 6 / σ2 * η ^ 2 ∂P :=
          integral_mono (integrable_finsetSum _ fun i _ => hwi i) (integrable_const _)
            fun ω => hsum _
      _ = 6 / σ2 * η ^ 2 := by simp

/-! ### The remainder (20.49) and Theorem 20.8 -/

omit [MeasurableSpace Ω] [MeasurableSpace S] [DecidableEq k] in
/-- Hansen, proof of Theorem 20.8, p. 739 (`e_K = e + r_K`): the score at `β_K` splits as
`n⁻¹∑ᵢX_{Ki}(m(Xᵢ) − X_{Ki}′β) + n⁻¹∑ᵢX_{Ki}eᵢ`. -/
theorem norm_score_split (b : S → k → ℝ) (X : ℕ → Ω → S) (e : ℕ → Ω → ℝ) (m : S → ℝ)
    (β : k → ℝ) (n : ℕ) (ω : Ω) :
    asy_score b X (fun i ω => m (X i ω) + e i ω) β n ω =
      asy_score b X (fun i ω => m (X i ω)) β n ω +
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, e i ω • b (X i ω) := by
  rw [asy_score, asy_score, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_smul]
  congr 1
  ring

omit [MeasurableSpace S] in
/-- Hansen, (20.47)–(20.49), p. 740 (algebra): if `Q̂_K(β̂ − β) = s_r + s_e` with `Q̂_K`
nonsingular, then `a′(β̂ − β) = a′Q_K⁻¹s_e + a′(Q̂_K⁻¹ − Q_K⁻¹)s_e + a′Q̂_K⁻¹s_r`. -/
theorem norm_decomp {Qh Qi : Matrix k k ℝ} (hu : IsUnit Qh.det) {d sr se : k → ℝ}
    (h : Qh *ᵥ d = sr + se) (a : k → ℝ) :
    a ⬝ᵥ d = a ⬝ᵥ (Qi *ᵥ se) + a ⬝ᵥ ((Qh⁻¹ - Qi) *ᵥ se) + a ⬝ᵥ (Qh⁻¹ *ᵥ sr) := by
  have hd : d = Qh⁻¹ *ᵥ (sr + se) := by
    rw [← h, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  rw [hd, sub_mulVec, mulVec_add, dotProduct_add, dotProduct_sub]
  ring

/-- Hansen, (20.50), p. 740 (scaling): `√n/√V · n⁻¹ = (nV)^{−1/2}` for `n, V > 0`. -/
theorem norm_scale {n V : ℝ} (hn : 0 < n) (hV : 0 < V) : √n / √V * n⁻¹ = (√(n * V))⁻¹ := by
  rw [Real.sqrt_mul hn.le]
  have h1 : 0 < √n := Real.sqrt_pos.2 hn
  have h2 : 0 < √V := Real.sqrt_pos.2 hV
  have h3 : √n * √n = n := Real.mul_self_sqrt hn.le
  calc √n / √V * n⁻¹ = √n / √V * (√n * √n)⁻¹ := by rw [h3]
    _ = (√n * √V)⁻¹ := by field_simp

/-- Hansen, proof of Theorem 20.8, pp. 741–742: the term (20.49),
`(n/V_K)^{1/2}a_K′Q̂_K⁻¹n⁻¹∑ᵢX_{Ki}r_K(Xᵢ) →p 0`: on `‖Q̃_K − I_K‖ < 1/2` it is at most
`2σ⁻¹(n·s′Q_K⁻¹s)^{1/2}` (Cauchy–Schwarz, (20.52)), and
`E[n·s′Q_K⁻¹s] ≤ E[ζ_K(X)²r_K²] ≤ 2ζ_K²δ_K² → 0` ((20.46) with `e = 0`; the book's (20.54)). -/
theorem norm_term_49 [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) {m : S → ℝ} (hm : Measurable m)
    (hm2 : MemLp m 2 (P.map (X 0))) (he2 : MemLp (e 0) 2 P)
    {b : (K : ℕ) → S → Fin K → ℝ} (hbm : ∀ K, Measurable (b K))
    (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2) {σ2 : ℝ} (hσ0 : 0 < σ2)
    (hσ : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X 0 ω)) P →
      σ2 * ∫ ω, g (X 0 ω) ∂P ≤ ∫ ω, g (X 0 ω) * e 0 ω ^ 2 ∂P) {Kn : ℕ → ℕ}
    (hQt : TendstoInMeasure P
      (fun n ω => snorm (asy_qTilde (P.map (X 0)) (b (Kn n)) X n ω - 1)) atTop 0)
    (hζδ : Tendsto (fun n => ζ (Kn n) * asy_delta (P.map (X 0)) (b (Kn n)) m) atTop (𝓝 0))
    {a : (K : ℕ) → Fin K → ℝ} (ha : ∀ᶠ n in atTop, a (Kn n) ≠ 0) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      √(n : ℝ) / √(norm_VK P (X 0) (e 0) (b (Kn n)) (a (Kn n))) *
        (a (Kn n) ⬝ᵥ ((asy_qHat (b (Kn n)) X n ω)⁻¹ *ᵥ asy_score (b (Kn n)) X
          (fun i ω => m (X i ω)) (projCoef (P.map (X 0)) (b (Kn n)) m) n ω))) atTop 0 := by
  set μ := P.map (X 0) with hμ
  have hpr := hXe.measurable
  have hX0 : Measurable (X 0) := (hpr 0).fst
  have hXe0 : RandomSample P (fun i ω => (X i ω, (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) i ω)) :=
    hXe.comp (f := fun p : S × ℝ => (p.1, (0 : ℝ))) (measurable_fst.prodMk measurable_const)
  have h00 : MemLp (fun (_ : Ω) => (0 : ℝ)) 2 P := memLp_const 0
  set sc : (n : ℕ) → Ω → Fin (Kn n) → ℝ := fun n ω => asy_score (b (Kn n)) X
    (fun i ω => m (X i ω)) (projCoef μ (b (Kn n)) m) n ω with hsc
  set D : ℕ → Ω → ℝ := fun n ω => (n : ℝ) * (sc n ω ⬝ᵥ ((qXX μ (b (Kn n)))⁻¹ *ᵥ sc n ω))
    with hD
  have hD0 : ∀ n ω, 0 ≤ D n ω := fun n ω => by
    have := (hQ (Kn n)).inv.posSemidef.dotProduct_mulVec_nonneg (sc n ω)
    simp only [star_trivial] at this
    exact mul_nonneg (Nat.cast_nonneg n) this
  have hmom : ∀ n, 0 < n → Integrable (D n) P ∧
      ∫ ω, D n ω ∂P ≤ 2 * (ζ (Kn n) * asy_delta μ (b (Kn n)) m) ^ 2 := by
    intro n hn
    have h46 := eq_20_46 hXe0 hm hm2 h00 (hbm (Kn n)) (hb2 _) (hQ _) (fun j => by simp)
      (hζ (Kn n)) hn
    have hmo := asy_zetaSq_moments hX0 h00 hm hm2 (hbm (Kn n)) (hb2 _) (hQ _) (hζ (Kn n))
    simp only [add_zero] at h46 hmo
    obtain ⟨hi, hb⟩ := h46
    obtain ⟨-, -, -, hb'⟩ := hmo
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine ⟨hi.const_mul _, ?_⟩
    simp only [hD]
    rw [integral_const_mul]
    have e0 : ∫ ω, zetaSq μ (b (Kn n)) (X 0 ω) * (0 : ℝ) ^ 2 ∂P = 0 := by simp
    rw [e0, mul_zero, add_zero] at hb'
    calc (n : ℝ) * ∫ ω, sc n ω ⬝ᵥ ((qXX μ (b (Kn n)))⁻¹ *ᵥ sc n ω) ∂P
        ≤ n * ((n : ℝ)⁻¹ * (2 * ζ (Kn n) ^ 2 * asy_deltaSq μ (b (Kn n)) m)) := by
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) hn'.le
          exact mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = 2 * (ζ (Kn n) * asy_delta μ (b (Kn n)) m) ^ 2 := by
          rw [mul_pow, asy_delta_sq]
          field_simp
  have hc : Tendsto (fun n => 2 * (ζ (Kn n) * asy_delta μ (b (Kn n)) m) ^ 2) atTop (𝓝 0) := by
    simpa using (hζδ.pow 2).const_mul 2
  have hsqrt : TendstoInMeasure P (fun n ω => √(D n ω)) atTop 0 := by
    refine asy_tendstoInMeasure_of_moment (p := 2) (V := D) (fun n ω => ?_) ?_ ?_ hc
    · rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hD0 n ω)]
    · filter_upwards [eventually_gt_atTop 0] with n hn using (hmom n hn).1
    · filter_upwards [eventually_gt_atTop 0] with n hn using (hmom n hn).2
  refine asy_tendstoInMeasure_of_dom hQt hsqrt (η := 1 / 2) (c := 2 * √(1 / σ2))
    (by norm_num) (by positivity) ?_
  filter_upwards [eventually_gt_atTop 0, ha] with n hn han ω hd
  obtain ⟨hqpos, hσq, hVpos, -⟩ :=
    norm_V_facts hX0 he2 (hbm _) (hb2 _) (hQ _) (hζ (Kn n)) hσ0 hσ han
  obtain ⟨hRt, hRR, -, hRu⟩ := asy_qInvSqrt_props (hQ (Kn n))
  set V := norm_VK P (X 0) (e 0) (b (Kn n)) (a (Kn n)) with hV
  set q := a (Kn n) ⬝ᵥ ((qXX μ (b (Kn n)))⁻¹ *ᵥ a (Kn n)) with hq
  set R := asy_qInvSqrt μ (b (Kn n)) with hR
  set M := asy_qTilde μ (b (Kn n)) X n ω with hM
  set y := R *ᵥ sc n ω with hy
  set u := R *ᵥ a (Kn n) with hu
  have hd' : snorm (M - 1) ≤ 1 / 2 := by
    rw [abs_of_nonneg (asy_snorm_nonneg _)] at hd; exact hd.le
  obtain ⟨-, -, hinv, -⟩ := asy_inv_bound hd' (by norm_num)
  have hMR : M = R * asy_qHat (b (Kn n)) X n ω * R := rfl
  have hval : a (Kn n) ⬝ᵥ ((asy_qHat (b (Kn n)) X n ω)⁻¹ *ᵥ sc n ω) = u ⬝ᵥ (M⁻¹ *ᵥ y) := by
    rw [norm_inv_sandwich hRu (asy_qHat (b (Kn n)) X n ω), ← hMR, ← mulVec_mulVec,
      ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hRt]
  have huu : vnorm u = √q := by
    rw [vnorm, hu, dotProduct_mulVec, ← mulVec_transpose, hRt, mulVec_mulVec, hRR,
      dotProduct_comm]
  have hyy : vnorm y = √(sc n ω ⬝ᵥ ((qXX μ (b (Kn n)))⁻¹ *ᵥ sc n ω)) := by
    rw [vnorm, hy, dotProduct_mulVec, ← mulVec_transpose, hRt, mulVec_mulVec, hRR,
      dotProduct_comm]
  have hb1 : |u ⬝ᵥ (M⁻¹ *ᵥ y)| ≤ 2 * (√q * vnorm y) := by
    have h1 := eq_B_12 u (M⁻¹ *ᵥ y)
    have h2 := hinv y
    have h3 : vnorm (M⁻¹ *ᵥ y) ≤ 2 * vnorm y := by linarith
    rw [huu] at h1
    calc |u ⬝ᵥ (M⁻¹ *ᵥ y)| ≤ √q * vnorm (M⁻¹ *ᵥ y) := h1
      _ ≤ √q * (2 * vnorm y) := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
      _ = 2 * (√q * vnorm y) := by ring
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hqV : √q / √V ≤ √(1 / σ2) := by
    rw [← Real.sqrt_div' _ hVpos.le]
    exact Real.sqrt_le_sqrt (by rw [div_le_div_iff₀ hVpos hσ0]; linarith)
  change |√(n : ℝ) / √V * (a (Kn n) ⬝ᵥ ((asy_qHat (b (Kn n)) X n ω)⁻¹ *ᵥ sc n ω))| ≤
    2 * √(1 / σ2) * |√(D n ω)|
  rw [hval, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (Real.sqrt_nonneg _), hD]
  simp only
  rw [Real.sqrt_mul (Nat.cast_nonneg n), ← hyy]
  have hy0 := (norms_vnorm_sq y).2
  calc √(n : ℝ) / √V * |u ⬝ᵥ (M⁻¹ *ᵥ y)| ≤ √(n : ℝ) / √V * (2 * (√q * vnorm y)) :=
        mul_le_mul_of_nonneg_left hb1 (by positivity)
    _ = 2 * (√q / √V) * (√(n : ℝ) * vnorm y) := by ring
    _ ≤ 2 * √(1 / σ2) * (√(n : ℝ) * vnorm y) := by gcongr

/-- Measurability of the least squares coefficient `β̂_K` (for each `n`). -/
theorem norm_measurable_betaHat {b : S → k → ℝ} (hb : Measurable b) {X : ℕ → Ω → S}
    (hX : ∀ i, Measurable (X i)) {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (n : ℕ) :
    Measurable fun ω => asy_betaHat b X Y n ω := by
  have hXv : Measurable fun ω (j : Fin n) => X j ω := measurable_pi_iff.mpr fun j => hX j
  have hQ : Measurable fun ω => asy_qHat b X n ω := by
    have : (fun ω => asy_qHat b X n ω) = fun ω => norm_qHatv b n (fun j => X j ω) :=
      funext fun ω => norm_qHat_eq b X n ω
    rw [this]
    exact (norm_measurable_qHatv hb n).comp hXv
  have hv : Measurable fun ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω • b (X i ω) :=
    measurable_pi_iff.mpr fun j => by
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        (hY i).mul (((measurable_pi_apply j).comp hb).comp (hX i)))
  exact norm_measurable_mulVec' (norm_measurable_inv.comp hQ) hv

/-- **Theorem 20.8** (Hansen, p. 723; proof pp. 739–741), (20.26) in the form
`√n(a_K′β̂_K − a_K′β_K)/V_K^{1/2} →d N(0, 1)` (by `norm_linear_functional`,
`θ̂_K − θ + a(r_K) = a_K′β̂_K − a_K′β_K` for a linear functional `a`; see
`theorem_20_8_functional`). Setting: a random sample `(Xᵢ, eᵢ)`, `Yᵢ = m(Xᵢ) + eᵢ` with
`E[e | X] = 0` (as `E[g(X)e] = 0` for `E[g(X)²] < ∞`), measurable square-integrable bases with
`Q_K > 0` and `ζ_K(X)² ≤ ζ_K²` a.s., Assumption 20.2 (`norm_Assumption202`), `K = Kₙ → ∞`,
`a_K ≠ 0` eventually; Assumption 20.1 enters through its consequences `‖Q̃_K − I_K‖ →p 0`
(Theorem 20.4) and `ζ_K²/n → 0`, taken as hypotheses as in `theorem_20_6`. -/
theorem theorem_20_8 [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) {m : S → ℝ} (hm : Measurable m)
    (hm2 : MemLp m 2 (P.map (X 0))) (he2 : MemLp (e 0) 2 P)
    (hmean : ∀ g : S → ℝ, Measurable g → MemLp (fun ω => g (X 0 ω)) 2 P →
      ∫ ω, g (X 0 ω) * e 0 ω ∂P = 0)
    {b : (K : ℕ) → S → Fin K → ℝ} (hbm : ∀ K, Measurable (b K))
    (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2) {σ2 : ℝ}
    (hA : norm_Assumption202 P (X 0) (e 0) σ2 b m ζ) {Kn : ℕ → ℕ}
    (hKinf : Tendsto Kn atTop atTop)
    (hQt : TendstoInMeasure P
      (fun n ω => snorm (asy_qTilde (P.map (X 0)) (b (Kn n)) X n ω - 1)) atTop 0)
    (hζn : Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 / n) atTop (𝓝 0))
    {a : (K : ℕ) → Fin K → ℝ} (ha : ∀ᶠ n in atTop, a (Kn n) ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
      (a (Kn n) ⬝ᵥ asy_betaHat (b (Kn n)) X (fun i ω => m (X i ω) + e i ω) n ω -
        a (Kn n) ⬝ᵥ projCoef (P.map (X 0)) (b (Kn n)) m) /
        √(norm_VK P (X 0) (e 0) (b (Kn n)) (a (Kn n)))) atTop id (fun _ => P)
      (gaussianReal 0 1) := by
  obtain ⟨hui, hσ0, hσ, hζδK⟩ := hA
  set μ := P.map (X 0) with hμ
  have hpr := hXe.measurable
  have hX : ∀ i, Measurable (X i) := fun i => (hpr i).fst
  have he : ∀ i, Measurable (e i) := fun i => (hpr i).snd
  have hX0 := hX 0
  obtain ⟨σb, hσb0, hσb'⟩ := norm_sigmaBar (he 0) hui
  have hσb : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X 0 ω)) P →
      ∫ ω, g (X 0 ω) * e 0 ω ^ 2 ∂P ≤ σb * ∫ ω, g (X 0 ω) ∂P :=
    fun g hg hg0 hgi => (hσb' g hg hg0 hgi).2
  have hζδ : Tendsto (fun n => ζ (Kn n) * asy_delta μ (b (Kn n)) m) atTop (𝓝 0) :=
    hζδK.comp hKinf
  have h47 := norm_clt hXe he2 hmean hbm hb2 hQ hζ hui hσ0 hσ hζn ha
  have h48 := norm_term_48 hXe he2 hmean hσb0 hσb hbm hb2 hQ hζ hσ0 hσ hQt ha
  have h49 := norm_term_49 hXe hm hm2 he2 hbm hb2 hQ hζ hσ0 hσ hQt hζδ ha
  set V : ℕ → ℝ := fun n => norm_VK P (X 0) (e 0) (b (Kn n)) (a (Kn n)) with hV
  set T : ℕ → Ω → ℝ := fun n ω => √(n : ℝ) *
      (a (Kn n) ⬝ᵥ asy_betaHat (b (Kn n)) X (fun i ω => m (X i ω) + e i ω) n ω -
        a (Kn n) ⬝ᵥ projCoef μ (b (Kn n)) m) / √(V n) with hT
  set T47 : ℕ → Ω → ℝ := fun n ω => ∑ i : Fin n, (√(n * V n))⁻¹ *
      (b (Kn n) (X i ω) ⬝ᵥ ((qXX μ (b (Kn n)))⁻¹ *ᵥ a (Kn n)) * e i ω) with hT47
  set T48 : ℕ → Ω → ℝ := fun n ω => √(n : ℝ) / √(V n) *
      (a (Kn n) ⬝ᵥ (((asy_qHat (b (Kn n)) X n ω)⁻¹ - (qXX μ (b (Kn n)))⁻¹) *ᵥ
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, e i ω • b (Kn n) (X i ω)))) with hT48
  set T49 : ℕ → Ω → ℝ := fun n ω => √(n : ℝ) / √(V n) *
      (a (Kn n) ⬝ᵥ ((asy_qHat (b (Kn n)) X n ω)⁻¹ *ᵥ asy_score (b (Kn n)) X
        (fun i ω => m (X i ω)) (projCoef μ (b (Kn n)) m) n ω)) with hT49
  -- on `‖Q̃_K − I_K‖ < 1/2`, `T = T47 + T48 + T49`
  have hE : TendstoInMeasure P (fun n ω => T n ω - T47 n ω - T48 n ω - T49 n ω) atTop 0 := by
    refine asy_tendstoInMeasure_of_dom hQt (T := fun _ _ => (0 : ℝ))
      (modes_tendstoInMeasure_of_tendsto_const (P := P) tendsto_const_nhds)
      (η := 1 / 2) (c := 1) (by norm_num) one_pos ?_
    filter_upwards [eventually_gt_atTop 0, ha] with n hn han ω hd
    obtain ⟨-, -, hVpos, -⟩ :=
      norm_V_facts hX0 he2 (hbm _) (hb2 _) (hQ _) (hζ (Kn n)) hσ0 hσ han
    have hd' : snorm (asy_qTilde μ (b (Kn n)) X n ω - 1) ≤ 1 / 2 := by
      rw [abs_of_nonneg (asy_snorm_nonneg _)] at hd; exact hd.le
    obtain ⟨-, hTu, -, -⟩ := asy_inv_bound hd' (by norm_num)
    have hQhu : IsUnit (asy_qHat (b (Kn n)) X n ω).det := by
      have hQt' : asy_qTilde μ (b (Kn n)) X n ω =
          asy_qInvSqrt μ (b (Kn n)) * asy_qHat (b (Kn n)) X n ω * asy_qInvSqrt μ (b (Kn n)) :=
        rfl
      rw [hQt', det_mul, det_mul] at hTu
      exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hTu)
    have hsub := asy_qHat_betaHat_sub (b (Kn n)) X (fun i ω => m (X i ω) + e i ω) n ω
      (projCoef μ (b (Kn n)) m) hQhu
    rw [norm_score_split] at hsub
    have hdec := norm_decomp (Qi := (qXX μ (b (Kn n)))⁻¹) hQhu hsub (a (Kn n))
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h47e : T47 n ω = √(n : ℝ) / √(V n) * (a (Kn n) ⬝ᵥ ((qXX μ (b (Kn n)))⁻¹ *ᵥ
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, e i ω • b (Kn n) (X i ω)))) := by
      have hTs : ((qXX μ (b (Kn n)))⁻¹)ᵀ = (qXX μ (b (Kn n)))⁻¹ := norm_qXX_inv_transpose _ _
      rw [lp_dot_symm hTs, smul_dotProduct, smul_eq_mul, ← mul_assoc, norm_scale hn' hVpos,
        sum_dotProduct, Finset.mul_sum]
      simp only [hT47, smul_dotProduct, smul_eq_mul]
      rw [← Fin.sum_univ_eq_sum_range (fun i => (√(n * V n))⁻¹ *
        (e i ω * (b (Kn n) (X i ω) ⬝ᵥ ((qXX μ (b (Kn n)))⁻¹ *ᵥ a (Kn n))))) n]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hTe : T n ω = √(n : ℝ) / √(V n) *
        (a (Kn n) ⬝ᵥ (asy_betaHat (b (Kn n)) X (fun i ω => m (X i ω) + e i ω) n ω -
          projCoef μ (b (Kn n)) m)) := by
      simp only [hT, dotProduct_sub]
      ring
    rw [hTe, h47e, hdec]
    simp only [hT48, hT49, abs_zero, mul_zero]
    apply le_of_eq
    rw [abs_eq_zero]
    ring
  have hR : TendstoInMeasure P (fun n ω => T n ω - T47 n ω) atTop 0 := by
    have h1 := stochorder_isop_add (stochorder_isop_add hE h48) h49
    refine h1.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [hT48, hT49]
    ring
  have hTm : ∀ n, Measurable (T n) := fun n => by
    have hβ := norm_measurable_betaHat (hbm (Kn n)) hX
      (Y := fun i ω => m (X i ω) + e i ω) (fun i => (hm.comp (hX i)).add (he i)) n
    exact ((measurable_const.mul ((norm_measurable_dot_const _ hβ).sub measurable_const)).div_const
      _)
  have hT47m : ∀ n, Measurable (T47 n) := fun n =>
    Finset.measurable_sum _ fun i _ => measurable_const.mul
      (((asy_measurable_dot (hbm (Kn n)) _).comp (hX i)).mul (he i))
  have hfin := eq_2_1_7 h47 hR fun n => ((hTm n).sub (hT47m n)).aemeasurable
  have e1 : (fun (n : ℕ) ω => T47 n ω + (T n ω - T47 n ω)) = T := by
    funext n ω; ring
  rw [e1] at hfin
  exact hfin

/-- **Theorem 20.8** (Hansen, p. 723), (20.26) for a linear functional `θ = a(m)` of the
regression function: with `a_K = (a(X_{K1}), …, a(X_{KK}))′ ≠ 0`, `θ̂_K = a(m̂_K)` and
`m̂_K = X_K′β̂_K`, `√n(θ̂_K − θ + a(r_K))/V_K^{1/2} →d N(0, 1)`. -/
theorem theorem_20_8_functional [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) {m : S → ℝ} (hm : Measurable m)
    (hm2 : MemLp m 2 (P.map (X 0))) (he2 : MemLp (e 0) 2 P)
    (hmean : ∀ g : S → ℝ, Measurable g → MemLp (fun ω => g (X 0 ω)) 2 P →
      ∫ ω, g (X 0 ω) * e 0 ω ∂P = 0)
    {b : (K : ℕ) → S → Fin K → ℝ} (hbm : ∀ K, Measurable (b K))
    (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2) {σ2 : ℝ}
    (hA : norm_Assumption202 P (X 0) (e 0) σ2 b m ζ) {Kn : ℕ → ℕ}
    (hKinf : Tendsto Kn atTop atTop)
    (hQt : TendstoInMeasure P
      (fun n ω => snorm (asy_qTilde (P.map (X 0)) (b (Kn n)) X n ω - 1)) atTop 0)
    (hζn : Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 / n) atTop (𝓝 0))
    (A : (S → ℝ) →ₗ[ℝ] ℝ) (ha : ∀ᶠ n in atTop, (fun j => A (fun x => b (Kn n) x j)) ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
      (A (fun x => b (Kn n) x ⬝ᵥ asy_betaHat (b (Kn n)) X (fun i ω => m (X i ω) + e i ω) n ω) -
        A m + A (asy_rK (P.map (X 0)) (b (Kn n)) m)) /
        √(norm_VK P (X 0) (e 0) (b (Kn n)) (fun j => A (fun x => b (Kn n) x j)))) atTop id
      (fun _ => P) (gaussianReal 0 1) := by
  have h := theorem_20_8 hXe hm hm2 he2 hmean hbm hb2 hQ hζ hA hKinf hQt hζn
    (a := fun K j => A (fun x => b K x j)) ha
  convert h using 4 with n ω
  rw [(norm_linear_functional A (P.map (X 0)) (b (Kn n)) m 0).1,
    (norm_linear_functional A (P.map (X 0)) (b (Kn n)) m _).2]
  ring

/-- **Theorem 20.8** (Hansen, p. 723) under the book's proof rate: with `K ≥ 1` eventually and
`ζ_K²K/n → 0`, the hypotheses `‖Q̃_K − I_K‖ →p 0` (Theorem 20.4) and `ζ_K²/n → 0` of
`theorem_20_8` hold. -/
theorem norm_theorem_20_8_of_rate [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) {m : S → ℝ} (hm : Measurable m)
    (hm2 : MemLp m 2 (P.map (X 0))) (he2 : MemLp (e 0) 2 P)
    (hmean : ∀ g : S → ℝ, Measurable g → MemLp (fun ω => g (X 0 ω)) 2 P →
      ∫ ω, g (X 0 ω) * e 0 ω ∂P = 0)
    {b : (K : ℕ) → S → Fin K → ℝ} (hbm : ∀ K, Measurable (b K))
    (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2) {σ2 : ℝ}
    (hA : norm_Assumption202 P (X 0) (e 0) σ2 b m ζ) {Kn : ℕ → ℕ}
    (hKinf : Tendsto Kn atTop atTop)
    (hrate : Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 * Kn n / n) atTop (𝓝 0))
    {a : (K : ℕ) → Fin K → ℝ} (ha : ∀ᶠ n in atTop, a (Kn n) ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
      (a (Kn n) ⬝ᵥ asy_betaHat (b (Kn n)) X (fun i ω => m (X i ω) + e i ω) n ω -
        a (Kn n) ⬝ᵥ projCoef (P.map (X 0)) (b (Kn n)) m) /
        √(norm_VK P (X 0) (e 0) (b (Kn n)) (a (Kn n)))) atTop id (fun _ => P)
      (gaussianReal 0 1) := by
  have hX : RandomSample P X := hXe.comp measurable_fst
  have hK : ∀ᶠ n in atTop, 0 < Kn n := hKinf.eventually (eventually_gt_atTop 0)
  refine theorem_20_8 hXe hm hm2 he2 hmean hbm hb2 hQ hζ hA hKinf
    (theorem_20_4 hX hbm hb2 hQ hζ hrate) ?_ ha
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hrate
  filter_upwards [hK] with n hn
  have h1 : (1 : ℝ) ≤ Kn n := by exact_mod_cast hn
  rw [mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) h1) (Nat.cast_nonneg _)
    |>.trans_eq (by ring)

/-! ### Regression estimation (§20.14) -/

/-- **Theorem 20.9** (Hansen, p. 723), (20.27): for the regression function at a point `x`
(`a(m) = m(x)`, `a_K = X_K(x)`, `V_K(x) = X_K(x)′Q_K⁻¹Ω_KQ_K⁻¹X_K(x)`), under the hypotheses of
`theorem_20_8` with `X_K(x) ≠ 0` eventually,
`√n(m̂_K(x) − m(x) + r_K(x))/V_K(x)^{1/2} →d N(0, 1)`. -/
theorem theorem_20_9 [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) {m : S → ℝ} (hm : Measurable m)
    (hm2 : MemLp m 2 (P.map (X 0))) (he2 : MemLp (e 0) 2 P)
    (hmean : ∀ g : S → ℝ, Measurable g → MemLp (fun ω => g (X 0 ω)) 2 P →
      ∫ ω, g (X 0 ω) * e 0 ω ∂P = 0)
    {b : (K : ℕ) → S → Fin K → ℝ} (hbm : ∀ K, Measurable (b K))
    (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2) {σ2 : ℝ}
    (hA : norm_Assumption202 P (X 0) (e 0) σ2 b m ζ) {Kn : ℕ → ℕ}
    (hKinf : Tendsto Kn atTop atTop)
    (hQt : TendstoInMeasure P
      (fun n ω => snorm (asy_qTilde (P.map (X 0)) (b (Kn n)) X n ω - 1)) atTop 0)
    (hζn : Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 / n) atTop (𝓝 0)) (x : S)
    (hx : ∀ᶠ n in atTop, b (Kn n) x ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
      (b (Kn n) x ⬝ᵥ asy_betaHat (b (Kn n)) X (fun i ω => m (X i ω) + e i ω) n ω - m x +
        asy_rK (P.map (X 0)) (b (Kn n)) m x) /
        √(norm_VK P (X 0) (e 0) (b (Kn n)) (b (Kn n) x))) atTop id (fun _ => P)
      (gaussianReal 0 1) := by
  have h := theorem_20_8 hXe hm hm2 he2 hmean hbm hb2 hQ hζ hA hKinf hQt hζn
    (a := fun K => b K x) hx
  convert h using 4 with n ω
  rw [asy_rK]
  ring

/-- Hansen, §20.14, p. 724: under conditional homoskedasticity `E[e² | X] = σ²` (in the form
`E[g(X)e²] = σ²E[g(X)]`), `V_K(x) = σ²ζ_K(x)²`. -/
theorem norm_homoskedastic_V {X0 : Ω → S} (hX0 : Measurable X0) {e0 : Ω → ℝ}
    (he2 : MemLp e0 2 P) {b : S → k → ℝ} (hbm : Measurable b)
    (hb2 : ∀ j, MemLp (fun x => b x j) 2 (P.map X0)) (hQ : (qXX (P.map X0) b).PosDef) {ζ : ℝ}
    (hζ : ∀ᵐ ω ∂P, zetaSq (P.map X0) b (X0 ω) ≤ ζ ^ 2) {σ2 : ℝ}
    (hσ : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X0 ω)) P →
      ∫ ω, g (X0 ω) * e0 ω ^ 2 ∂P = σ2 * ∫ ω, g (X0 ω) ∂P) (x : S) :
    norm_VK P X0 e0 b (b x) = σ2 * zeta (P.map X0) b x ^ 2 := by
  obtain ⟨hi, hE⟩ := norm_integral_W_sq hX0 hbm hb2 hQ (b x)
  rw [norm_VK_eq (norm_integrable_entry hX0 he2 hbm hb2 hQ hζ),
    hσ _ ((asy_measurable_dot hbm _).pow_const 2) (fun _ => sq_nonneg _) hi, hE,
    regb_zeta_sq hb2, zetaSq]

/-! ### Undersmoothing (§20.15) -/

/-- Hansen, (20.56), p. 742: `V_K(x) ≥ ζ_K(x)²σ²` (from (20.52) with `a_K = X_K(x)`). -/
theorem eq_20_56 {X0 : Ω → S} (hX0 : Measurable X0) {e0 : Ω → ℝ} {b : S → k → ℝ}
    (hbm : Measurable b) (hb2 : ∀ j, MemLp (fun x => b x j) 2 (P.map X0))
    (hQ : (qXX (P.map X0) b).PosDef)
    (hint : ∀ i j, Integrable (fun ω => b (X0 ω) i * b (X0 ω) j * e0 ω ^ 2) P) {σ2 : ℝ}
    (hσ : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X0 ω)) P →
      σ2 * ∫ ω, g (X0 ω) ∂P ≤ ∫ ω, g (X0 ω) * e0 ω ^ 2 ∂P) (x : S) :
    zeta (P.map X0) b x ^ 2 * σ2 ≤ norm_VK P X0 e0 b (b x) := by
  have h := eq_20_52 hX0 hbm hb2 hQ hint hσ (b x)
  rw [regb_zeta_sq hb2, zetaSq, mul_comm]
  exact h

/-- Hansen, (20.57), p. 742: if `X ∈ A` almost surely, `x ∈ A` and some uniform bound on `A` is
attainable, then `|r_K(x)| ≤ (1 + ζ_K(x))δ*_K`, and `≤ 2ζ_K(x)δ*_K` when `ζ_K(x) ≥ 1` (true when
the basis contains a constant, `regb_one_le_zeta`; the book uses this without comment). -/
theorem eq_20_57 {μ : Measure S} [IsProbabilityMeasure μ] {K : ℕ} {b : S → Fin K → ℝ}
    {m : S → ℝ} (h : Assumption21 μ b m) {A : Set S} (hA : ∀ᵐ y ∂μ, y ∈ A)
    (hne : ∃ d, 0 ≤ d ∧ ∃ β : Fin K → ℝ, ∀ y ∈ A, |m y - b y ⬝ᵥ β| ≤ d) {x : S} (hx : x ∈ A) :
    |asy_rK μ b m x| ≤ (1 + zeta μ b x) * deltaStar b m A ∧
      (1 ≤ zeta μ b x → |asy_rK μ b m x| ≤ 2 * zeta μ b x * deltaStar b m A) := by
  set δs := deltaStar b m A with hδs
  set z := zeta μ b x with hz
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hδ0 : 0 ≤ δs := deltaStar_nonneg _ _ _
  have key : ∀ ε, 0 < ε → |asy_rK μ b m x| ≤ (1 + z) * (δs + ε) := by
    intro ε hε
    obtain ⟨β, hβ⟩ := basics_exists_le_deltaStar_add hne hε
    have hc : 0 ≤ δs + ε := by linarith
    set γ := β - projCoef μ b m with hγ
    -- `γ′Q_Kγ ≤ E[(X_K′β − m)²] ≤ (δ* + ε)²`
    have hise : asy_ise μ b m β ≤ (δs + ε) ^ 2 := by
      have hint : Integrable (fun y => (b y ⬝ᵥ β - m y) ^ 2) μ :=
        ((lp_memLp_dot h.memLp_X β).sub h.memLp_Y).integrable_sq
      calc asy_ise μ b m β ≤ ∫ _y, (δs + ε) ^ 2 ∂μ := by
            refine integral_mono_ae hint (integrable_const _) ?_
            filter_upwards [hA] with y hy
            have h1 := hβ y hy
            rw [abs_sub_comm] at h1
            exact (sq_le_sq₀ (abs_nonneg _) hc).mpr h1 |>.trans' (by rw [sq_abs])
        _ = (δs + ε) ^ 2 := by simp
    have hquad : γ ⬝ᵥ (qXX μ b *ᵥ γ) ≤ (δs + ε) ^ 2 := by
      have := eq_20_44 h β
      linarith [asy_deltaSq_nonneg μ b m]
    have hbx : (b x ⬝ᵥ γ) ^ 2 ≤ (z * (δs + ε)) ^ 2 := by
      have h1 := regb_christoffel h.memLp_X h.posDef x γ
      rw [← qXX_quad h.memLp_X γ] at h1
      rw [mul_pow, hz, regb_zeta_sq h.memLp_X]
      exact h1.trans (mul_le_mul_of_nonneg_left hquad (regb_zetaSq_nonneg h.memLp_X x))
    have hbx' : |b x ⬝ᵥ γ| ≤ z * (δs + ε) :=
      abs_le_of_sq_le_sq' hbx (mul_nonneg hz0 hc) |> fun h => abs_le.mpr h
    have hr : asy_rK μ b m x = (m x - b x ⬝ᵥ β) + b x ⬝ᵥ γ := by
      simp only [asy_rK, hγ, dotProduct_sub]
      ring
    rw [hr]
    calc |(m x - b x ⬝ᵥ β) + b x ⬝ᵥ γ| ≤ |m x - b x ⬝ᵥ β| + |b x ⬝ᵥ γ| := abs_add_le _ _
      _ ≤ (δs + ε) + z * (δs + ε) := add_le_add (hβ x hx) hbx'
      _ = (1 + z) * (δs + ε) := by ring
  have h1 : |asy_rK μ b m x| ≤ (1 + z) * δs := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1z : 0 < 1 + z := by linarith
    have := key (ε / (1 + z)) (div_pos hε h1z)
    calc |asy_rK μ b m x| ≤ (1 + z) * (δs + ε / (1 + z)) := this
      _ = (1 + z) * δs + ε := by field_simp
  refine ⟨h1, fun hz1 => h1.trans ?_⟩
  nlinarith

/-- **Theorem 20.10** (Hansen, p. 724; proof p. 742), (20.28): under the hypotheses of
Theorem 20.9, if the regressors lie in `A` almost surely, `x ∈ A`, `m` is bounded on `A`, every
basis contains the constant (so `ζ_K(x) ≥ 1`, needed for the second inequality of (20.57) and
not stated in the book), and `nδ*_K² → 0` (undersmoothing, `δ*_K` computed on `A`), then
`√n(m̂_K(x) − m(x))/V_K(x)^{1/2} →d N(0, 1)`: by (20.56)–(20.57), `n r_K(x)²/V_K(x) ≤
4nδ*_K²/σ² → 0` ((20.55)). -/
theorem theorem_20_10 [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) {m : S → ℝ} (hm : Measurable m)
    (hm2 : MemLp m 2 (P.map (X 0))) (he2 : MemLp (e 0) 2 P)
    (hmean : ∀ g : S → ℝ, Measurable g → MemLp (fun ω => g (X 0 ω)) 2 P →
      ∫ ω, g (X 0 ω) * e 0 ω ∂P = 0)
    {b : (K : ℕ) → S → Fin K → ℝ} (hbm : ∀ K, Measurable (b K))
    (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2) {σ2 : ℝ}
    (hA : norm_Assumption202 P (X 0) (e 0) σ2 b m ζ) {Kn : ℕ → ℕ}
    (hKinf : Tendsto Kn atTop atTop)
    (hQt : TendstoInMeasure P
      (fun n ω => snorm (asy_qTilde (P.map (X 0)) (b (Kn n)) X n ω - 1)) atTop 0)
    (hζn : Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 / n) atTop (𝓝 0)) {A : Set S}
    (hsupp : ∀ᵐ y ∂(P.map (X 0)), y ∈ A) (hmA : ∃ C, ∀ y ∈ A, |m y| ≤ C)
    (hconst : ∀ K, 0 < K → ∃ i₀ : Fin K, ∀ y, b K y i₀ = 1)
    (hus : Tendsto (fun n : ℕ => (n : ℝ) * deltaStar (b (Kn n)) m A ^ 2) atTop (𝓝 0))
    {x : S} (hxA : x ∈ A) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
      (b (Kn n) x ⬝ᵥ asy_betaHat (b (Kn n)) X (fun i ω => m (X i ω) + e i ω) n ω - m x) /
        √(norm_VK P (X 0) (e 0) (b (Kn n)) (b (Kn n) x))) atTop id (fun _ => P)
      (gaussianReal 0 1) := by
  set μ := P.map (X 0) with hμ
  have hX0 : Measurable (X 0) := (hXe.measurable 0).fst
  have hP : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hX0.aemeasurable).mpr inferInstance
  have hσ0 := hA.2.1
  have hσ := hA.2.2.1
  have hK : ∀ᶠ n in atTop, 0 < Kn n := hKinf.eventually (eventually_gt_atTop 0)
  have hx : ∀ᶠ n in atTop, b (Kn n) x ≠ 0 := by
    filter_upwards [hK] with n hn
    obtain ⟨i₀, hi₀⟩ := hconst (Kn n) hn
    intro h0
    have := congrFun h0 i₀
    rw [hi₀, Pi.zero_apply] at this
    exact one_ne_zero this
  have h9 := theorem_20_9 hXe hm hm2 he2 hmean hbm hb2 hQ hζ hA hKinf hQt hζn x hx
  obtain ⟨C, hC⟩ := hmA
  have hne : ∀ K, ∃ d, 0 ≤ d ∧ ∃ β : Fin K → ℝ, ∀ y ∈ A, |m y - b K y ⬝ᵥ β| ≤ d := fun K =>
    ⟨|C|, abs_nonneg _, 0, fun y hy => by
      rw [dotProduct_zero, sub_zero]; exact (hC y hy).trans (le_abs_self C)⟩
  set V : ℕ → ℝ := fun n => norm_VK P (X 0) (e 0) (b (Kn n)) (b (Kn n) x) with hV
  set t : ℕ → ℝ := fun n => √(n : ℝ) * asy_rK μ (b (Kn n)) m x / √(V n) with ht
  have hbound : ∀ᶠ n in atTop,
      |t n| ≤ 2 / √σ2 * √((n : ℝ) * deltaStar (b (Kn n)) m A ^ 2) := by
    filter_upwards [hK] with n hn
    obtain ⟨i₀, hi₀⟩ := hconst (Kn n) hn
    have hz1 := regb_one_le_zeta (hb2 (Kn n)) (hQ _) hi₀ x
    have hr := (eq_20_57 ⟨hm2, hb2 (Kn n), hQ _⟩ hsupp (hne (Kn n)) hxA).2 hz1
    have hV56 := eq_20_56 hX0 (hbm (Kn n)) (hb2 _) (hQ _)
      (norm_integrable_entry hX0 he2 (hbm _) (hb2 _) (hQ _) (hζ (Kn n))) hσ x
    set z := zeta μ (b (Kn n)) x
    set δs := deltaStar (b (Kn n)) m A
    have hδ0 : 0 ≤ δs := deltaStar_nonneg _ _ _
    have hz0 : 0 < z := by linarith
    have hs0 : 0 < √σ2 := Real.sqrt_pos.2 hσ0
    have hVpos : 0 < V n := lt_of_lt_of_le (by positivity) hV56
    have hsV : z * √σ2 ≤ √(V n) := by
      rw [← Real.sqrt_sq hz0.le, ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt hV56
    have hsn : √((n : ℝ) * δs ^ 2) = √(n : ℝ) * δs := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hδ0]
    rw [hsn, ht]
    simp only
    rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (Real.sqrt_pos.2 hVpos), div_le_iff₀ (Real.sqrt_pos.2 hVpos)]
    have hn0 := Real.sqrt_nonneg (n : ℝ)
    calc √(n : ℝ) * |asy_rK μ (b (Kn n)) m x| ≤ √(n : ℝ) * (2 * z * δs) :=
          mul_le_mul_of_nonneg_left hr hn0
      _ = 2 / √σ2 * (√(n : ℝ) * δs) * (z * √σ2) := by field_simp
      _ ≤ 2 / √σ2 * (√(n : ℝ) * δs) * √(V n) :=
          mul_le_mul_of_nonneg_left hsV (by positivity)
  have ht0 : Tendsto t atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => 2 / √σ2 * √((n : ℝ) * deltaStar (b (Kn n)) m A ^ 2))
        atTop (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto 0).comp hus).const_mul (2 / √σ2)
      simpa using this
    exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hbound) hlim
  have hY : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => -t n) atTop (fun _ => 0) :=
    modes_tendstoInMeasure_of_tendsto_const (by simpa using ht0.neg)
  have hfin := eq_2_1_7 h9 hY fun n => aemeasurable_const
  convert hfin using 3 with n ω
  simp only [ht, hV]
  ring

/-! ### A concrete instance -/

/-- Hansen, §§20.13–20.15 (example): the regressor coordinate `Xᵢ` of `asy_uniformPairs`. -/
def norm_uX (i : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ := (ω i).1

/-- Hansen, §§20.13–20.15 (example): the error coordinate `eᵢ` of `asy_uniformPairs`. -/
def norm_ue (i : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ := (ω i).2

/-- Hansen, §§20.13–20.15 (example): for `X, e` independent `U[−1, 1]`,
`E[g(X)e] = 0` and `E[g(X)e²] = E[g(X)]/3` for every measurable `g` (so `E[e | X] = 0` and
`E[e² | X] = σ² = 1/3`, homoskedastic). -/
theorem norm_uniform_moments {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, g (norm_uX 0 ω) * norm_ue 0 ω ∂asy_uniformPairs = 0 ∧
      ∫ ω, g (norm_uX 0 ω) * norm_ue 0 ω ^ 2 ∂asy_uniformPairs =
        1 / 3 * ∫ ω, g (norm_uX 0 ω) ∂asy_uniformPairs := by
  have : IsProbabilityMeasure regb_uniform := regb_uniform_isProbabilityMeasure
  obtain ⟨-, -, h0, hX, -⟩ := asy_uniformPairs_props
  have hm0 : Measurable fun ω : ℕ → ℝ × ℝ => ω 0 := measurable_pi_apply 0
  have hX0 : Measurable fun ω : ℕ → ℝ × ℝ => (ω 0).1 := measurable_fst.comp hm0
  have hf1 : Measurable fun q : ℝ × ℝ => g q.1 * q.2 := (hg.comp measurable_fst).mul measurable_snd
  have hf2 : Measurable fun q : ℝ × ℝ => g q.1 * q.2 ^ 2 :=
    (hg.comp measurable_fst).mul (measurable_snd.pow_const 2)
  have hI1 := integral_map (μ := asy_uniformPairs) hm0.aemeasurable hf1.aestronglyMeasurable
  have hI2 := integral_map (μ := asy_uniformPairs) hm0.aemeasurable hf2.aestronglyMeasurable
  have hI3 := integral_map (μ := asy_uniformPairs) hX0.aemeasurable hg.aestronglyMeasurable
  rw [h0, integral_prod_mul g (fun y => y), regb_integral_uniform (fun y => y),
    integral_id] at hI1
  rw [h0, integral_prod_mul g (fun y => y ^ 2), regb_integral_uniform (fun y => y ^ 2),
    integral_pow] at hI2
  rw [hX] at hI3
  constructor
  · have : ∫ ω, g (norm_uX 0 ω) * norm_ue 0 ω ∂asy_uniformPairs =
        (∫ x, g x ∂regb_uniform) * (1 / 2 * (((1 : ℝ) ^ 2 - (-1) ^ 2) / 2)) := hI1.symm
    rw [this]
    norm_num
  · have : ∫ ω, g (norm_uX 0 ω) * norm_ue 0 ω ^ 2 ∂asy_uniformPairs =
        (∫ x, g x ∂regb_uniform) * (1 / 2 * (((1 : ℝ) ^ (2 + 1) - (-1) ^ (2 + 1)) / (2 + 1))) :=
      hI2.symm
    rw [this, show ∫ ω, g (norm_uX 0 ω) ∂asy_uniformPairs = ∫ x, g x ∂regb_uniform from hI3.symm]
    norm_num
    ring

/-- Hansen, Theorems 20.8–20.10, pp. 723–724 (non-vacuity): for `Xᵢ, eᵢ` independent `U[−1, 1]`
(`E[e | X] = 0`, `E[e² | X] = 1/3`), `m` any polynomial, the power basis (which contains the
constant), `ζ_K = K`, `K = ⌊n^{1/4}⌋` and `x₀ ∈ [−1, 1]`: Assumption 20.2 holds with `σ² = 1/3`
(`δ_K = δ*_K = 0` once `K > deg m`), `V_K(x) = ζ_K(x)²/3` (homoskedastic case), and every
hypothesis of `theorem_20_9` (so of `theorem_20_8` with `a_K = X_K(x₀)`) and of
`theorem_20_10` holds; their conclusions follow. -/
theorem norm_uniform_instance (p : Polynomial ℝ) {x0 : ℝ} (hx0 : x0 ∈ Set.Icc (-1 : ℝ) 1) :
    norm_Assumption202 asy_uniformPairs (norm_uX 0) (norm_ue 0) (1 / 3) powerBasis
        (fun x => p.eval x) (fun K => (K : ℝ)) ∧
      (∀ K x, norm_VK asy_uniformPairs (norm_uX 0) (norm_ue 0) (powerBasis K) (powerBasis K x) =
        1 / 3 * zeta (asy_uniformPairs.map (norm_uX 0)) (powerBasis K) x ^ 2) ∧
      (haveI : IsProbabilityMeasure asy_uniformPairs := asy_uniformPairs_props.1
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
        (powerBasis (asy_Kn n) x0 ⬝ᵥ asy_betaHat (powerBasis (asy_Kn n)) norm_uX
          (fun i ω => p.eval (norm_uX i ω) + norm_ue i ω) n ω - p.eval x0 +
          asy_rK (asy_uniformPairs.map (norm_uX 0)) (powerBasis (asy_Kn n)) (fun x => p.eval x)
            x0) /
          √(norm_VK asy_uniformPairs (norm_uX 0) (norm_ue 0) (powerBasis (asy_Kn n))
            (powerBasis (asy_Kn n) x0))) atTop id (fun _ => asy_uniformPairs)
        (gaussianReal 0 1)) ∧
      (haveI : IsProbabilityMeasure asy_uniformPairs := asy_uniformPairs_props.1
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
        (powerBasis (asy_Kn n) x0 ⬝ᵥ asy_betaHat (powerBasis (asy_Kn n)) norm_uX
          (fun i ω => p.eval (norm_uX i ω) + norm_ue i ω) n ω - p.eval x0) /
          √(norm_VK asy_uniformPairs (norm_uX 0) (norm_ue 0) (powerBasis (asy_Kn n))
            (powerBasis (asy_Kn n) x0))) atTop id (fun _ => asy_uniformPairs)
        (gaussianReal 0 1)) := by
  have : IsProbabilityMeasure regb_uniform := regb_uniform_isProbabilityMeasure
  obtain ⟨hP, hXe, -, hX, he⟩ := asy_uniformPairs_props
  have hXe' : RandomSample asy_uniformPairs (fun i ω => (norm_uX i ω, norm_ue i ω)) := hXe
  have hXs : RandomSample asy_uniformPairs norm_uX := hXe'.comp measurable_fst
  have hX0 : Measurable (norm_uX 0) := hXs.measurable 0
  have he0 : Measurable (norm_ue 0) := (hXe'.comp measurable_snd).measurable 0
  have hXm : asy_uniformPairs.map (norm_uX 0) = regb_uniform := hX
  have hmm : Measurable fun x => p.eval x := p.continuous.measurable
  have hsupp : ∀ᵐ x ∂(asy_uniformPairs.map (norm_uX 0)), x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [hXm]; exact regb_uniform_ae_mem
  have hesupp : ∀ᵐ ω ∂asy_uniformPairs, norm_ue 0 ω ∈ Set.Icc (-1 : ℝ) 1 := by
    have h := regb_uniform_ae_mem
    rw [← he] at h
    exact ae_of_ae_map he0.aemeasurable h
  have he2 : MemLp (norm_ue 0) 2 asy_uniformPairs :=
    MemLp.of_bound he0.aestronglyMeasurable 1 (hesupp.mono fun ω hω => by
      rw [Real.norm_eq_abs]; exact abs_le.mpr hω)
  have hb2 : ∀ K j, MemLp (fun x => powerBasis K x j) 2 (asy_uniformPairs.map (norm_uX 0)) :=
    fun K j => by rw [hXm]; exact regb_memLp_powerBasis_uniform K j
  have hm2 : MemLp (fun x => p.eval x) 2 (asy_uniformPairs.map (norm_uX 0)) := by
    rw [hXm]; exact regb_memLp_of_continuous regb_uniform_ae_mem p.continuous
  have hQ : ∀ K, (qXX (asy_uniformPairs.map (norm_uX 0)) (powerBasis K)).PosDef :=
    fun K => by rw [hXm]; exact asy_qXX_powerBasis_uniform_posDef K
  have hζ : ∀ K, ∀ᵐ ω ∂asy_uniformPairs,
      zetaSq (asy_uniformPairs.map (norm_uX 0)) (powerBasis K) (norm_uX 0 ω) ≤ (K : ℝ) ^ 2 := by
    intro K
    rw [hXm]
    have h := regb_uniform_ae_mem
    rw [← hXm] at h
    exact (ae_of_ae_map hX0.aemeasurable h).mono fun ω hω =>
      regb_zetaSq_powerBasis_uniform_le K hω
  have hmean : ∀ g : ℝ → ℝ, Measurable g → MemLp (fun ω => g (norm_uX 0 ω)) 2 asy_uniformPairs →
      ∫ ω, g (norm_uX 0 ω) * norm_ue 0 ω ∂asy_uniformPairs = 0 :=
    fun g hg _ => (norm_uniform_moments hg).1
  -- `δ_K = δ*_K = 0` for `K > deg p`
  have hδs : ∀ K, p.natDegree < K →
      deltaStar (powerBasis K) (fun x => p.eval x) (Set.Icc (-1) 1) = 0 := fun K hK =>
    le_antisymm (basics_deltaStar_powerBasis_le le_rfl hK fun x _ => by simp)
      (deltaStar_nonneg _ _ _)
  have hPm : IsProbabilityMeasure (asy_uniformPairs.map (norm_uX 0)) := by
    rw [hXm]; infer_instance
  have hδ : ∀ K, p.natDegree < K →
      asy_delta (asy_uniformPairs.map (norm_uX 0)) (powerBasis K) (fun x => p.eval x) = 0 := by
    intro K hK
    obtain ⟨β, hβ⟩ := basics_exists_powerBasis_of_natDegree_lt hK
    have h14 := eq_20_14 ⟨hm2, hb2 K, hQ K⟩ hsupp ⟨0, le_rfl, β, fun x _ => by rw [hβ x]; simp⟩
    rw [hδs K hK] at h14
    exact le_antisymm h14 (Real.sqrt_nonneg _)
  have hKinf : Tendsto asy_Kn atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp
      tendsto_natCast_atTop_atTop)
  have hA : norm_Assumption202 asy_uniformPairs (norm_uX 0) (norm_ue 0) (1 / 3) powerBasis
      (fun x => p.eval x) (fun K => (K : ℝ)) := by
    refine ⟨fun η hη => ⟨1, fun g hg hg0 hgi => ?_⟩, by norm_num, fun g hg hg0 hgi => ?_, ?_⟩
    · have hz : (fun ω => g (norm_uX 0 ω) * {t : ℝ | 1 < t}.indicator id (norm_ue 0 ω ^ 2))
          =ᵐ[asy_uniformPairs] fun _ => 0 := by
        filter_upwards [hesupp] with ω hω
        have : ¬ (1 < norm_ue 0 ω ^ 2) := not_lt.mpr (by
          rw [sq_le_one_iff_abs_le_one]; exact abs_le.mpr hω)
        rw [Set.indicator_of_notMem (show norm_ue 0 ω ^ 2 ∉ {t : ℝ | 1 < t} from this), mul_zero]
      refine ⟨(integrable_zero _ _ _).congr hz.symm, ?_⟩
      rw [integral_congr_ae hz, integral_zero]
      exact mul_nonneg hη.le (integral_nonneg fun ω => hg0 _)
    · rw [(norm_uniform_moments hg).2]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop p.natDegree] with K hK
      rw [hδ K hK, mul_zero]
  have hQt := theorem_20_4 hXs asy_measurable_powerBasis hb2 hQ (ζ := fun K => (K : ℝ)) hζ
    asy_Kn_rate
  have hζn : Tendsto (fun n : ℕ => ((asy_Kn n : ℕ) : ℝ) ^ 2 / n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) asy_Kn_rate
    rcases Nat.eq_zero_or_pos (asy_Kn n) with h | h
    · simp [h]
    · have h1 : (1 : ℝ) ≤ (asy_Kn n : ℕ) := by exact_mod_cast h
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) h1)
        (Nat.cast_nonneg _)
  have hconst : ∀ K, 0 < K → ∃ i₀ : Fin K, ∀ y, powerBasis K y i₀ = 1 :=
    fun K hK => ⟨⟨0, hK⟩, fun y => by simp [powerBasis]⟩
  have hx : ∀ᶠ n in atTop, powerBasis (asy_Kn n) x0 ≠ 0 := by
    filter_upwards [hKinf.eventually (eventually_gt_atTop 0)] with n hn
    intro h0
    have := congrFun h0 ⟨0, hn⟩
    simp [powerBasis] at this
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    p.continuous.continuousOn
  have hmA : ∃ C, ∀ y ∈ Set.Icc (-1 : ℝ) 1, |p.eval y| ≤ C :=
    ⟨C, fun y hy => by have := hC y hy; rwa [Real.norm_eq_abs] at this⟩
  have hus : Tendsto (fun n : ℕ => (n : ℝ) *
      deltaStar (powerBasis (asy_Kn n)) (fun x => p.eval x) (Set.Icc (-1) 1) ^ 2) atTop
      (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hKinf.eventually (eventually_gt_atTop p.natDegree)] with n hn
    rw [hδs _ hn]
    ring
  refine ⟨hA, fun K x => norm_homoskedastic_V hX0 he2 (asy_measurable_powerBasis K) (hb2 K)
    (hQ K) (hζ K) (fun g hg _ _ => (norm_uniform_moments hg).2) x, ?_, ?_⟩
  · exact theorem_20_9 hXe' hmm hm2 he2 hmean asy_measurable_powerBasis hb2 hQ hζ hA hKinf hQt
      hζn x0 hx
  · exact theorem_20_10 hXe' hmm hm2 he2 hmean asy_measurable_powerBasis hb2 hQ hζ hA hKinf hQt
      hζn hsupp hmA hconst hus hx0

end Hansen.SeriesRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Nonparametric instrumental variables (§§20.26–20.29)

Hansen, *Econometrics* (2022), §20.26 (pp. 731–732), §20.27 (pp. 732–733), §20.28
(pp. 733–734) and §20.29 (pp. 734–735).

* (20.36) and p. 732: with `X = Z + u`, `u` independent of `Z`, the reduced form of `X^j` on
  powers of `Z` has coefficients `E[(z + u)^j] = Σ_{k ≤ j} C(j, k) E[u^{j−k}] z^k`
  (`npiv_moment_expand`); the coefficient matrix is lower triangular with unit diagonal, hence
  nonsingular for every `K = L` (`npiv_gamma_lowerTriangular`, `npiv_gamma_det`), and for
  `K = 3`, `E u = 0`, `E u² = σ²` it is `[[1,0,0],[0,1,0],[3σ²,0,1]]` (`npiv_gamma_three`).
* Proposition 20.1: for an integral operator `(Tδ)(z) = ∫ δ(x) f(x | z) dx`, `m` is identified
  (the unique solution of (20.37) in the class of functions for which the integrals exist) iff
  completeness holds (`prop_20_1`).
* The non-identification example: with `f(x | z) = 1/2` on `[z − 1, z + 1]` every 2-periodic `δ`
  integrating to zero on `[−1, 1]` satisfies (20.38) (`npiv_periodic_null`, footnote 10), in
  particular `δ(x) = sin(πx)` (`npiv_sin_pi_null`), so completeness fails
  (`npiv_not_complete`). The printed `δ(x) = sin(x/π)` is wrong: at `z = 1` the integral is
  `π(1 − cos(2/π)) > 0` (`npiv_sin_div_pi_printed_false`). `R² = 0.75` (`npiv_rsq`).
* (20.39): with `K = n^{1/(2r+2s+1)}` both terms of `K^{−s} + K^r (K/n)^{1/2}` equal
  `n^{−s/(2r+2s+1)}` (`npiv_rate_balance`); for `r > 0` the exponents are below the
  series-regression ones (`npiv_rate_slower`).
* §20.29: in `Y = m(X₁) + β₂X₂ + e`, `E[e | X₁] = 0`, every `β₂` is consistent with the moment
  condition for a suitable `m` (`npiv_partially_linear_not_identified`).
-/

open MeasureTheory intervalIntegral Real

namespace Hansen.SeriesRegression

/-- Hansen, (20.36) and p. 732: for `X = z + u`, `E[X^j] = Σ_{k ≤ j} C(j, k) E[u^{j−k}] z^k`
(the reduced-form coefficients of `X^j` on `1, z, …, z^j`). -/
theorem npiv_moment_expand {ν : Measure ℝ} (j : ℕ)
    (hint : ∀ k ≤ j, Integrable (fun u : ℝ => u ^ k) ν) (z : ℝ) :
    ∫ u, (z + u) ^ j ∂ν =
      ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (∫ u, u ^ (j - k) ∂ν) * z ^ k := by
  have e : (fun u : ℝ => (z + u) ^ j) =
      fun u => ∑ k ∈ Finset.range (j + 1), z ^ k * u ^ (j - k) * (j.choose k : ℝ) := by
    funext u; rw [add_pow]
  rw [e, MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [show (fun u : ℝ => z ^ k * u ^ (j - k) * (j.choose k : ℝ)) =
      fun u => (z ^ k * (j.choose k : ℝ)) * u ^ (j - k) by funext u; ring,
      MeasureTheory.integral_const_mul]
    ring
  · intro k hk
    exact ((hint (j - k) (Nat.sub_le j k)).const_mul (z ^ k)).mul_const _

/-- Hansen, (20.36), p. 732: the reduced-form coefficient matrix of `(X, X², …, X^K)` on
`(Z, Z², …, Z^K)` (intercepts ignored), entry `(j, k)` = `C(j+1, k+1) μ_{j−k}` for `k ≤ j`,
where `μ_i = E u^i`. -/
noncomputable def npivGamma (K : ℕ) (μ : ℕ → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  fun j k => if (k : ℕ) ≤ j then (((j : ℕ) + 1).choose ((k : ℕ) + 1) : ℝ) * μ (j - k) else 0

/-- Hansen, p. 732: the coefficient matrix is lower triangular. -/
theorem npiv_gamma_lowerTriangular (K : ℕ) (μ : ℕ → ℝ) : (npivGamma K μ).BlockTriangular
    OrderDual.toDual := by
  intro j k hjk
  have : ¬ ((k : ℕ) ≤ j) := by
    intro h
    exact (not_lt.mpr (Fin.le_iff_val_le_val.mpr h)) hjk
  simp [npivGamma, this]

/-- Hansen, p. 732: "lower triangular and full rank ... for any values of `K = L`": with
`μ₀ = 1` the diagonal is one, so `det Γ = 1`. -/
theorem npiv_gamma_det (K : ℕ) {μ : ℕ → ℝ} (hμ : μ 0 = 1) : (npivGamma K μ).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (npiv_gamma_lowerTriangular K μ)]
  refine Finset.prod_eq_one fun j _ => ?_
  simp [npivGamma, hμ]

/-- Hansen, p. 732: for `K = 3`, `E u = 0`, `E u² = σ²`, the coefficient matrix is
`[[1, 0, 0], [0, 1, 0], [3σ², 0, 1]]`. -/
theorem npiv_gamma_three {μ : ℕ → ℝ} (h0 : μ 0 = 1) (h1 : μ 1 = 0) (σ2 : ℝ) (h2 : μ 2 = σ2) :
    npivGamma 3 μ = !![1, 0, 0; 0, 1, 0; 3 * σ2, 0, 1] := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [npivGamma, h0, h1, h2, Nat.choose]

/-- Hansen, (20.37)–(20.38), p. 732: the integral operator `(Tδ)(z) = ∫ δ(x) f(x | z) dx`. -/
noncomputable def npivOp (f : ℝ → ℝ → ℝ) (δ : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ x, δ x * f x z

/-- Hansen, p. 732: the class of functions for which every integral in (20.37) exists. -/
def NpivClass (f : ℝ → ℝ → ℝ) : Set (ℝ → ℝ) :=
  {δ | ∀ z, Integrable (fun x => δ x * f x z)}

/-- **Proposition 20.1** (Hansen, p. 733): `m` is identified by (20.37) within the class of
functions for which the integrals exist — any two solutions with the same reduced form `μ(z)`
coincide — if and only if completeness holds: `∫ δ(x) f(x | z) dx = 0` for all `z` implies
`δ = 0`. -/
theorem prop_20_1 (f : ℝ → ℝ → ℝ) :
    (∀ m₁ ∈ NpivClass f, ∀ m₂ ∈ NpivClass f, npivOp f m₁ = npivOp f m₂ → m₁ = m₂) ↔
      (∀ δ ∈ NpivClass f, npivOp f δ = 0 → δ = 0) := by
  constructor
  · intro h δ hδ h0
    have hz : (0 : ℝ → ℝ) ∈ NpivClass f := fun z => by simp
    exact h δ hδ 0 hz (by rw [h0]; funext z; simp [npivOp])
  · intro h m₁ h₁ m₂ h₂ heq
    have hsub : (m₁ - m₂) ∈ NpivClass f := fun z => by
      exact ((h₁ z).sub (h₂ z)).congr (Filter.Eventually.of_forall fun x => by simp [sub_mul])
    have h0 : npivOp f (m₁ - m₂) = 0 := by
      funext z
      have := congrFun heq z
      simp only [npivOp, Pi.sub_apply, sub_mul, Pi.zero_apply] at this ⊢
      rw [integral_sub (h₁ z) (h₂ z), this, sub_self]
    exact sub_eq_zero.mp (h _ hsub h0)

/-- Hansen, p. 733: the reduced-form conditional density of `X = Z + u`, `u ∼ U[−1, 1]`,
`f(x | z) = 1/2` on `[z − 1, z + 1]`. -/
noncomputable def npivUnifDens (x z : ℝ) : ℝ :=
  (Set.Icc (z - 1) (z + 1)).indicator (fun _ => (1 : ℝ) / 2) x

/-- Hansen, p. 733: for this density, `(Tδ)(z) = (1/2) ∫_{z−1}^{z+1} δ`. -/
theorem npiv_op_unif (δ : ℝ → ℝ) (z : ℝ) :
    npivOp npivUnifDens δ z = (1 / 2) * ∫ x in (z - 1)..(z + 1), δ x := by
  have hle : z - 1 ≤ z + 1 := by linarith
  rw [npivOp, intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc,
    ← MeasureTheory.integral_const_mul]
  rw [← MeasureTheory.integral_indicator measurableSet_Icc]
  congr 1
  funext x
  by_cases hx : x ∈ Set.Icc (z - 1) (z + 1)
  · simp [npivUnifDens, hx, mul_comm]
  · simp [npivUnifDens, hx]

/-- Hansen, p. 733, footnote 10: every `2`-periodic `δ` that integrates to zero on `[−1, 1]`
satisfies (20.38) for the uniform reduced form. -/
theorem npiv_periodic_null {δ : ℝ → ℝ} (hper : Function.Periodic δ 2)
    (h0 : ∫ x in (-1 : ℝ)..1, δ x = 0) (z : ℝ) : npivOp npivUnifDens δ z = 0 := by
  rw [npiv_op_unif]
  have := hper.intervalIntegral_add_eq (z - 1) (-1)
  rw [show z - 1 + 2 = z + 1 by ring, show (-1 : ℝ) + 2 = 1 by ring] at this
  rw [this, h0, mul_zero]

/-- Hansen, p. 733 (corrected): `δ(x) = sin(πx)` integrates to zero over every interval of
length `2`, so it satisfies (20.38). -/
theorem npiv_sin_pi_null (z : ℝ) : npivOp npivUnifDens (fun x => Real.sin (Real.pi * x)) z = 0 := by
  rw [npiv_op_unif]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h := intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hpi
    (a := z - 1) (b := z + 1)
  rw [h, integral_sin]
  have e1 : Real.pi * (z + 1) = Real.pi * (z - 1) + 2 * Real.pi := by ring
  rw [e1, Real.cos_add_two_pi]
  ring

/-- Hansen, p. 733 (corrected): completeness fails for the uniform reduced form, so `m` is not
identified: `δ(x) = sin(πx)` is a nonzero solution of (20.38) in the class. -/
theorem npiv_not_complete :
    ¬ ∀ δ ∈ NpivClass npivUnifDens, npivOp npivUnifDens δ = 0 → δ = 0 := by
  intro h
  have hcl : (fun x => Real.sin (Real.pi * x)) ∈ NpivClass npivUnifDens := by
    intro z
    have hc : Continuous fun x => Real.sin (Real.pi * x) := by fun_prop
    have heq : (fun x => Real.sin (Real.pi * x) * npivUnifDens x z) =
        (Set.Icc (z - 1) (z + 1)).indicator fun x => Real.sin (Real.pi * x) * (1 / 2) := by
      funext x
      by_cases hx : x ∈ Set.Icc (z - 1) (z + 1) <;> simp [npivUnifDens, hx]
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact (hc.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  have := congrFun (h _ hcl (funext npiv_sin_pi_null)) (1 / 2)
  simp only [Pi.zero_apply] at this
  rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two] at this
  norm_num at this

/-- Hansen, p. 733 (misprint): the printed `δ(x) = sin(x/π)` does not satisfy (20.38): at
`z = 1`, `∫₀² sin(x/π) dx = π(1 − cos(2/π)) > 0`. -/
theorem npiv_sin_div_pi_printed_false :
    npivOp npivUnifDens (fun x => Real.sin (x / Real.pi)) 1 ≠ 0 := by
  rw [npiv_op_unif]
  have hpi : Real.pi⁻¹ ≠ 0 := inv_ne_zero Real.pi_ne_zero
  have h := intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hpi
    (a := 1 - 1) (b := 1 + 1)
  have e : (fun x => Real.sin (x / Real.pi)) = fun x => Real.sin (Real.pi⁻¹ * x) := by
    funext x; rw [div_eq_inv_mul]
  rw [e, h, integral_sin]
  have h2 : Real.pi⁻¹ * (1 + 1) = 2 / Real.pi := by ring
  have h0 : Real.pi⁻¹ * (1 - 1) = 0 := by ring
  rw [h2, h0, Real.cos_zero, inv_inv]
  have hpos : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  have hlt : 2 / Real.pi < Real.pi := by
    rw [div_lt_iff₀ Real.pi_pos]; nlinarith [Real.two_le_pi]
  have hc : Real.cos (2 / Real.pi) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hlt.le hpos
  have : 0 < Real.pi * (1 - Real.cos (2 / Real.pi)) :=
    mul_pos Real.pi_pos (by linarith)
  intro h'
  rw [smul_eq_mul] at h'
  nlinarith

/-- Hansen, p. 733: with `var Z = 1` and `u ∼ U[−1, 1]` (`var u = ∫_{−1}^{1} u²/2 = 1/3`), the
reduced form has `R² = var Z / (var Z + var u) = 0.75`. -/
theorem npiv_rsq : (∫ u in (-1 : ℝ)..1, u ^ 2 / 2) = 1 / 3 ∧
    (1 : ℝ) / (1 + (∫ u in (-1 : ℝ)..1, u ^ 2 / 2)) = 0.75 := by
  have h : (∫ u in (-1 : ℝ)..1, u ^ 2 / 2) = 1 / 3 := by
    rw [intervalIntegral.integral_div, integral_pow]; norm_num
  exact ⟨h, by rw [h]; norm_num⟩

/-- Hansen, (20.39), pp. 733–734: with `K = n^{1/(2r+2s+1)}`, the bias `K^{−s}` and the standard
deviation `K^r (K/n)^{1/2}` are both `n^{−s/(2r+2s+1)}`. -/
theorem npiv_rate_balance {n r s : ℝ} (hn : 0 < n) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    let K := n ^ (1 / (2 * r + 2 * s + 1))
    K ^ (-s) = n ^ (-s / (2 * r + 2 * s + 1)) ∧
      K ^ r * (K / n) ^ ((1 : ℝ) / 2) = n ^ (-s / (2 * r + 2 * s + 1)) := by
  intro K
  have hd : 0 < 2 * r + 2 * s + 1 := by linarith
  have hK : 0 < K := Real.rpow_pos_of_pos hn _
  refine ⟨?_, ?_⟩
  · rw [← Real.rpow_mul hn.le]; congr 1; field_simp
  · rw [Real.div_rpow hK.le hn.le, ← Real.rpow_mul hn.le, ← Real.rpow_mul hn.le,
      mul_div_assoc', ← Real.rpow_add hn, ← Real.rpow_sub hn]
    congr 1
    field_simp
    ring

/-- Hansen, §20.28, p. 734: for `r > 0` the NPIV rates `K ∼ n^{1/(2r+5)}` and `n^{−2/(2r+5)}`
(`s = 2`) are slower than the series-regression rates `n^{1/5}` and `n^{−2/5}`. -/
theorem npiv_rate_slower {r : ℝ} (hr : 0 < r) :
    1 / (2 * r + 2 * 2 + 1) < 1 / 5 ∧ 2 / (2 * r + 2 * 2 + 1) < 2 / 5 := by
  constructor <;> apply div_lt_div_of_pos_left <;> linarith

/-- Hansen, (20.41), p. 735: `Y = m(X₁) + β₂X₂ + e` with `E[e | X₁] = 0` is not identified: the
moment condition `m(x₁) + β₂ E[X₂ | X₁ = x₁] = E[Y | X₁ = x₁]` has a solution `m` for every
`β₂`. -/
theorem npiv_partially_linear_not_identified (EY EX2 : ℝ → ℝ) (β₂ : ℝ) :
    ∃ m : ℝ → ℝ, ∀ x₁, m x₁ + β₂ * EX2 x₁ = EY x₁ :=
  ⟨fun x₁ => EY x₁ - β₂ * EX2 x₁, fun x₁ => by ring⟩

end Hansen.SeriesRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 20.1–20.8

Hansen, *Econometrics* (2022), §20.32, pp. 743–745. Exercises 20.9–20.18 are empirical.

* Ex 20.1: the marginal effect at `X = 3` of `−1 + 2X + 5(X − 1)1{X ≥ 1} − 3(X − 2)1{X ≥ 2}` is
  `4` (`exercise_20_1`).
* Ex 20.2: a linear spline with three knots is non-decreasing iff `β₁`, `β₁ + β₂`,
  `β₁ + β₂ + β₃`, `β₁ + ⋯ + β₄` are all `≥ 0` (`exercise_20_2`).
* Ex 20.3: it is concave iff `β₂, β₃, β₄ ≤ 0` (`exercise_20_3`).
* Ex 20.4: the quadratic spline with three knots is concave iff `β₂`, `β₂ + β₃`,
  `β₂ + β₃ + β₄`, `β₂ + ⋯ + β₅` are all `≤ 0` (`exercise_20_4`), for the corrected basis
  `β₂x²`; the printed `β₂x³` is not piecewise quadratic (`exercise_20_4_printed_false`).
* Ex 20.5: a knot outside the sample support makes `X′X` singular: below every observation the
  truncated column is zero, above every observation it is collinear with `(1, x)`
  (`exercise_20_5_below`, `exercise_20_5_above`).
* Ex 20.6: the derivative estimator `m̂_K′(x) = Σ_{j ≥ 1} jβ̂ⱼx^{j−1} = a_K(x)′β̂` is linear in
  `β̂` (`exercise_20_6`); its asymptotic distribution is Theorem 20.8 with `a_K = X_K′(x)`.
* Ex 20.7: rescaling `Y` by `c` multiplies `CV(K)` by `c²` (`exercise_20_7_y`); rescaling `X`
  by `c ≠ 0` leaves `CV(K)` of a polynomial regression unchanged (`exercise_20_7_x`); neither
  changes the minimising `K` (`exercise_20_7_argmin`).
* Ex 20.8: (a) `E[e_K | Z] = E[r_K(X) | Z]`, not zero in general (`exercise_20_8_a`); (b) with
  `L = K` and `E[Z_K X_K′]` nonsingular, `β_K` can be chosen with `E[Z_K e_K] = 0`
  (`exercise_20_8_b`); (c) with `L > K` this can fail (`exercise_20_8_c`).
-/

open Matrix Filter Topology MeasureTheory Hayashi.FiniteSampleOLS

namespace Hansen.SeriesRegression

/-- Hansen, Exercise 20.1, p. 743: the estimated model. -/
noncomputable def ex1Model (x : ℝ) : ℝ :=
  -1 + 2 * x + 5 * truncPow 1 1 x - 3 * truncPow 1 2 x

/-- Hansen, Exercise 20.1, p. 743: the marginal effect at `X = 3` is `2 + 5 − 3 = 4`. -/
theorem exercise_20_1 : HasDerivAt ex1Model 4 3 := by
  have hev : (fun x : ℝ => 0 + 4 * x) =ᶠ[𝓝 3] ex1Model := by
    filter_upwards [Ioi_mem_nhds (show (2 : ℝ) < 3 by norm_num)] with y hy
    have h1 : (1 : ℝ) ≤ y := by have := Set.mem_Ioi.mp hy; linarith
    have h2 : (2 : ℝ) ≤ y := (Set.mem_Ioi.mp hy).le
    simp only [ex1Model, truncPow, h1, h2, ↓reduceIte, pow_one]
    ring
  have h : HasDerivAt (fun x : ℝ => 0 + 4 * x) 4 3 := by
    simpa using ((hasDerivAt_id (3 : ℝ)).const_mul 4).const_add 0
  exact h.congr_of_eventuallyEq hev.symm

/-- Hansen, Exercise 20.2, p. 743: the linear spline with three knots
`β₀ + β₁x + β₂(x − τ₁)₊ + β₃(x − τ₂)₊ + β₄(x − τ₃)₊`. -/
noncomputable def linSpline3 (β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃ x : ℝ) : ℝ :=
  β₀ + β₁ * x + β₂ * truncPow 1 τ₁ x + β₃ * truncPow 1 τ₂ x + β₄ * truncPow 1 τ₃ x

/-- Hansen, Exercise 20.2, p. 743 (proof step): increments of truncated linear functions over
`[x, y]` are nonnegative, at most `y − x`, and decrease as the knot moves right. -/
theorem ex_tp_incr {x y τ τ' : ℝ} (hxy : x ≤ y) (hτ : τ ≤ τ') :
    0 ≤ truncPow 1 τ' y - truncPow 1 τ' x ∧
      truncPow 1 τ' y - truncPow 1 τ' x ≤ truncPow 1 τ y - truncPow 1 τ x ∧
      truncPow 1 τ y - truncPow 1 τ x ≤ y - x := by
  simp only [truncPow, pow_one]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> linarith

/-- Hansen, Exercise 20.2, p. 743 (proof step): `m(y) − m(x)` for the three-knot spline. -/
theorem ex_lin3_sub (β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃ x y : ℝ) :
    linSpline3 β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃ y - linSpline3 β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃ x =
      β₁ * (y - x) + β₂ * (truncPow 1 τ₁ y - truncPow 1 τ₁ x) +
        β₃ * (truncPow 1 τ₂ y - truncPow 1 τ₂ x) + β₄ * (truncPow 1 τ₃ y - truncPow 1 τ₃ x) := by
  simp only [linSpline3]; ring

/-- Hansen, Exercise 20.2, p. 743 (proof step): on an interval between consecutive knots the
spline is linear; `truncPow 1 τ y − truncPow 1 τ x` for the three positions of `τ`. -/
theorem ex_tp_sub_of_le {x y τ : ℝ} (hxy : x ≤ y) :
    (τ ≤ x → truncPow 1 τ y - truncPow 1 τ x = y - x) ∧
      (y ≤ τ → truncPow 1 τ y - truncPow 1 τ x = 0) := by
  simp only [truncPow, pow_one]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [h, hxy.trans' h, ↓reduceIte]; ring
  · rcases h.lt_or_eq with h | h
    · simp [not_le.mpr h, not_le.mpr (lt_of_le_of_lt hxy h)]
    · subst h
      by_cases hx : y ≤ x
      · have : x = y := le_antisymm hxy hx
        subst this; simp
      · simp [hx]

/-- **Exercise 20.2** (Hansen, p. 743): for knots `τ₁ < τ₂ < τ₃` the linear spline is
non-decreasing iff `β₁ ≥ 0`, `β₁ + β₂ ≥ 0`, `β₁ + β₂ + β₃ ≥ 0` and `β₁ + β₂ + β₃ + β₄ ≥ 0`. -/
theorem exercise_20_2 (β₀ β₁ β₂ β₃ β₄ : ℝ) {τ₁ τ₂ τ₃ : ℝ} (h₁₂ : τ₁ < τ₂) (h₂₃ : τ₂ < τ₃) :
    Monotone (linSpline3 β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃) ↔
      0 ≤ β₁ ∧ 0 ≤ β₁ + β₂ ∧ 0 ≤ β₁ + β₂ + β₃ ∧ 0 ≤ β₁ + β₂ + β₃ + β₄ := by
  constructor
  · intro hm
    have seg : ∀ x y, x < y → linSpline3 β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃ y -
        linSpline3 β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃ x ≥ 0 := fun x y h => sub_nonneg.mpr (hm h.le)
    have d1 := seg (τ₁ - 1) τ₁ (by linarith)
    have d2 := seg τ₁ τ₂ h₁₂
    have d3 := seg τ₂ τ₃ h₂₃
    have d4 := seg τ₃ (τ₃ + 1) (by linarith)
    rw [ex_lin3_sub] at d1 d2 d3 d4
    rw [(ex_tp_sub_of_le (by linarith : τ₁ - 1 ≤ τ₁)).2 le_rfl,
      (ex_tp_sub_of_le (by linarith : τ₁ - 1 ≤ τ₁)).2 h₁₂.le,
      (ex_tp_sub_of_le (by linarith : τ₁ - 1 ≤ τ₁)).2 (h₁₂.trans h₂₃).le] at d1
    rw [(ex_tp_sub_of_le h₁₂.le).1 le_rfl, (ex_tp_sub_of_le h₁₂.le).2 le_rfl,
      (ex_tp_sub_of_le h₁₂.le).2 h₂₃.le] at d2
    rw [(ex_tp_sub_of_le h₂₃.le).1 h₁₂.le, (ex_tp_sub_of_le h₂₃.le).1 le_rfl,
      (ex_tp_sub_of_le h₂₃.le).2 le_rfl] at d3
    rw [(ex_tp_sub_of_le (by linarith : τ₃ ≤ τ₃ + 1)).1 (h₁₂.trans h₂₃).le,
      (ex_tp_sub_of_le (by linarith : τ₃ ≤ τ₃ + 1)).1 h₂₃.le,
      (ex_tp_sub_of_le (by linarith : τ₃ ≤ τ₃ + 1)).1 le_rfl] at d4
    have p2 : 0 < τ₂ - τ₁ := by linarith
    have p3 : 0 < τ₃ - τ₂ := by linarith
    refine ⟨by linarith, ?_, ?_, by linarith⟩
    · have : 0 ≤ (β₁ + β₂) * (τ₂ - τ₁) := by linarith
      exact nonneg_of_mul_nonneg_left this p2
    · have : 0 ≤ (β₁ + β₂ + β₃) * (τ₃ - τ₂) := by linarith
      exact nonneg_of_mul_nonneg_left this p3
  · rintro ⟨s1, s2, s3, s4⟩ x y hxy
    rw [← sub_nonneg, ex_lin3_sub]
    obtain ⟨a1, b1, c1⟩ := ex_tp_incr (τ := τ₁) (τ' := τ₁) hxy le_rfl
    obtain ⟨a2, b2, -⟩ := ex_tp_incr (τ := τ₁) (τ' := τ₂) hxy h₁₂.le
    obtain ⟨a3, b3, -⟩ := ex_tp_incr (τ := τ₂) (τ' := τ₃) hxy h₂₃.le
    set L1 := truncPow 1 τ₁ y - truncPow 1 τ₁ x
    set L2 := truncPow 1 τ₂ y - truncPow 1 τ₂ x
    set L3 := truncPow 1 τ₃ y - truncPow 1 τ₃ x
    have e : β₁ * (y - x) + β₂ * L1 + β₃ * L2 + β₄ * L3 =
        β₁ * ((y - x) - L1) + (β₁ + β₂) * (L1 - L2) + (β₁ + β₂ + β₃) * (L2 - L3) +
          (β₁ + β₂ + β₃ + β₄) * L3 := by ring
    rw [e]
    have := mul_nonneg s1 (sub_nonneg.mpr c1)
    have := mul_nonneg s2 (sub_nonneg.mpr b2)
    have := mul_nonneg s3 (sub_nonneg.mpr b3)
    have := mul_nonneg s4 a3
    linarith

/-- Hansen, Exercise 20.3, p. 743 (proof step): `x ↦ (x − τ)1{x ≥ τ} = max (x − τ) 0` is convex. -/
theorem ex_tp_convex (τ : ℝ) : ConvexOn ℝ Set.univ (truncPow 1 τ) := by
  have e : truncPow 1 τ = fun x => max (x - τ) 0 := by
    funext x
    simp only [truncPow, pow_one]
    split_ifs with h
    · exact (max_eq_left (by linarith)).symm
    · exact (max_eq_right (by linarith)).symm
  rw [e]
  exact (convexOn_id convex_univ |>.sub (concaveOn_const _ convex_univ)).sup
    (convexOn_const _ convex_univ)

/-- **Exercise 20.3** (Hansen, p. 743): for knots `τ₁ < τ₂ < τ₃` the linear spline is concave
iff `β₂ ≤ 0`, `β₃ ≤ 0` and `β₄ ≤ 0`. -/
theorem exercise_20_3 (β₀ β₁ β₂ β₃ β₄ : ℝ) {τ₁ τ₂ τ₃ : ℝ} (h₁₂ : τ₁ < τ₂) (h₂₃ : τ₂ < τ₃) :
    ConcaveOn ℝ Set.univ (linSpline3 β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃) ↔ β₂ ≤ 0 ∧ β₃ ≤ 0 ∧ β₄ ≤ 0 := by
  constructor
  · intro hc
    have key : ∀ x y z, x < y → y < z →
        (linSpline3 β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃ z - linSpline3 β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃ y) / (z - y) ≤
        (linSpline3 β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃ y - linSpline3 β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃ x) / (y - x) :=
      fun x y z hxy hyz => hc.slope_anti_adjacent (Set.mem_univ _) (Set.mem_univ _) hxy hyz
    set a := (τ₁ + τ₂) / 2
    set c := (τ₂ + τ₃) / 2
    have ha1 : τ₁ < a := by simp only [a]; linarith
    have ha2 : a < τ₂ := by simp only [a]; linarith
    have hc1 : τ₂ < c := by simp only [c]; linarith
    have hc2 : c < τ₃ := by simp only [c]; linarith
    have k1 := key (τ₁ - 1) τ₁ a (by linarith) ha1
    have k2 := key a τ₂ c ha2 hc1
    have k3 := key c τ₃ (τ₃ + 1) hc2 (by linarith)
    rw [ex_lin3_sub, ex_lin3_sub] at k1 k2 k3
    rw [(ex_tp_sub_of_le (by linarith : τ₁ - 1 ≤ τ₁)).2 le_rfl,
      (ex_tp_sub_of_le (by linarith : τ₁ - 1 ≤ τ₁)).2 h₁₂.le,
      (ex_tp_sub_of_le (by linarith : τ₁ - 1 ≤ τ₁)).2 (h₁₂.trans h₂₃).le,
      (ex_tp_sub_of_le ha1.le).1 le_rfl, (ex_tp_sub_of_le ha1.le).2 ha2.le,
      (ex_tp_sub_of_le ha1.le).2 (ha2.trans h₂₃).le] at k1
    rw [(ex_tp_sub_of_le ha2.le).1 ha1.le, (ex_tp_sub_of_le ha2.le).2 le_rfl,
      (ex_tp_sub_of_le ha2.le).2 h₂₃.le, (ex_tp_sub_of_le hc1.le).1 h₁₂.le,
      (ex_tp_sub_of_le hc1.le).1 le_rfl, (ex_tp_sub_of_le hc1.le).2 hc2.le] at k2
    rw [(ex_tp_sub_of_le hc2.le).1 (h₁₂.trans hc1).le, (ex_tp_sub_of_le hc2.le).1 hc1.le,
      (ex_tp_sub_of_le hc2.le).2 le_rfl,
      (ex_tp_sub_of_le (by linarith : τ₃ ≤ τ₃ + 1)).1 (h₁₂.trans h₂₃).le,
      (ex_tp_sub_of_le (by linarith : τ₃ ≤ τ₃ + 1)).1 h₂₃.le,
      (ex_tp_sub_of_le (by linarith : τ₃ ≤ τ₃ + 1)).1 le_rfl] at k3
    have e1 : ∀ s t : ℝ, t ≠ 0 → s * t / t = s := fun s t ht => by field_simp
    have n1 : a - τ₁ ≠ 0 := by linarith
    have n2 : τ₂ - a ≠ 0 := by linarith
    have n3 : c - τ₂ ≠ 0 := by linarith
    have n4 : τ₃ - c ≠ 0 := by linarith
    have r1 : (β₁ * (a - τ₁) + β₂ * (a - τ₁) + β₃ * 0 + β₄ * 0) / (a - τ₁) = β₁ + β₂ := by
      rw [show β₁ * (a - τ₁) + β₂ * (a - τ₁) + β₃ * 0 + β₄ * 0 = (β₁ + β₂) * (a - τ₁) by ring,
        e1 _ _ n1]
    have r2 : (β₁ * (τ₂ - a) + β₂ * (τ₂ - a) + β₃ * 0 + β₄ * 0) / (τ₂ - a) = β₁ + β₂ := by
      rw [show β₁ * (τ₂ - a) + β₂ * (τ₂ - a) + β₃ * 0 + β₄ * 0 = (β₁ + β₂) * (τ₂ - a) by ring,
        e1 _ _ n2]
    have r3 : (β₁ * (c - τ₂) + β₂ * (c - τ₂) + β₃ * (c - τ₂) + β₄ * 0) / (c - τ₂) =
        β₁ + β₂ + β₃ := by
      rw [show β₁ * (c - τ₂) + β₂ * (c - τ₂) + β₃ * (c - τ₂) + β₄ * 0 =
        (β₁ + β₂ + β₃) * (c - τ₂) by ring, e1 _ _ n3]
    have r4 : (β₁ * (τ₃ - c) + β₂ * (τ₃ - c) + β₃ * (τ₃ - c) + β₄ * 0) / (τ₃ - c) =
        β₁ + β₂ + β₃ := by
      rw [show β₁ * (τ₃ - c) + β₂ * (τ₃ - c) + β₃ * (τ₃ - c) + β₄ * 0 =
        (β₁ + β₂ + β₃) * (τ₃ - c) by ring, e1 _ _ n4]
    rw [r1] at k1
    rw [r2, r3] at k2
    rw [r4] at k3
    have r0 : (β₁ * (τ₁ - (τ₁ - 1)) + β₂ * 0 + β₃ * 0 + β₄ * 0) / (τ₁ - (τ₁ - 1)) = β₁ := by
      field_simp; ring
    have r5 : (β₁ * (τ₃ + 1 - τ₃) + β₂ * (τ₃ + 1 - τ₃) + β₃ * (τ₃ + 1 - τ₃) +
        β₄ * (τ₃ + 1 - τ₃)) / (τ₃ + 1 - τ₃) = β₁ + β₂ + β₃ + β₄ := by
      field_simp
    rw [r0] at k1
    rw [r5] at k3
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h2, h3, h4⟩
    have hconv := fun τ => ex_tp_convex τ
    have c2 := ((hconv τ₁).smul (neg_nonneg.mpr h2)).neg
    have c3 := ((hconv τ₂).smul (neg_nonneg.mpr h3)).neg
    have c4 := ((hconv τ₃).smul (neg_nonneg.mpr h4)).neg
    have caff : ConcaveOn ℝ Set.univ (fun x : ℝ => β₀ + β₁ * x) :=
      (LinearMap.mulLeft ℝ β₁).concaveOn convex_univ |>.add_const β₀ |>.congr
        (fun x _ => by simp [add_comm])
    have e : linSpline3 β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃ =
        (fun x => β₀ + β₁ * x) + -(-β₂ • truncPow 1 τ₁) + -(-β₃ • truncPow 1 τ₂) +
          -(-β₄ • truncPow 1 τ₃) := by
      funext x; simp [linSpline3]
    rw [e]
    exact ((caff.add c2).add c3).add c4

/-- Hansen, Exercise 20.4, p. 743 (corrected): the quadratic spline with three knots
`β₀ + β₁x + β₂x² + β₃(x − τ₁)²₊ + β₄(x − τ₂)²₊ + β₅(x − τ₃)²₊`. -/
noncomputable def quadSpline3 (β₀ β₁ β₂ β₃ β₄ β₅ τ₁ τ₂ τ₃ x : ℝ) : ℝ :=
  β₀ + β₁ * x + β₂ * x ^ 2 + β₃ * truncPow 2 τ₁ x + β₄ * truncPow 2 τ₂ x +
    β₅ * truncPow 2 τ₃ x

/-- Hansen, Exercise 20.4, p. 743 (proof step): the derivative of the quadratic spline is the
linear spline `β₁ + 2β₂x + 2β₃(x − τ₁)₊ + 2β₄(x − τ₂)₊ + 2β₅(x − τ₃)₊`. -/
theorem ex_quad3_hasDerivAt (β₀ β₁ β₂ β₃ β₄ β₅ τ₁ τ₂ τ₃ x : ℝ) :
    HasDerivAt (quadSpline3 β₀ β₁ β₂ β₃ β₄ β₅ τ₁ τ₂ τ₃)
      (linSpline3 β₁ (2 * β₂) (2 * β₃) (2 * β₄) (2 * β₅) τ₁ τ₂ τ₃ x) x := by
  have h1 := splapx_truncPow_hasDerivAt 0 τ₁ x
  have h2 := splapx_truncPow_hasDerivAt 0 τ₂ x
  have h3 := splapx_truncPow_hasDerivAt 0 τ₃ x
  have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have := (((((hasDerivAt_id x).const_mul β₁).const_add β₀).add (hp.const_mul β₂)).add
    (h1.const_mul β₃)).add (h2.const_mul β₄) |>.add (h3.const_mul β₅)
  convert this using 1
  · ext y; simp [quadSpline3]
  · simp [linSpline3]; ring

/-- **Exercise 20.4** (Hansen, p. 743, with the corrected basis `β₂x²`): for knots
`τ₁ < τ₂ < τ₃` the quadratic spline is concave iff `β₂ ≤ 0`, `β₂ + β₃ ≤ 0`,
`β₂ + β₃ + β₄ ≤ 0` and `β₂ + β₃ + β₄ + β₅ ≤ 0`. -/
theorem exercise_20_4 (β₀ β₁ β₂ β₃ β₄ β₅ : ℝ) {τ₁ τ₂ τ₃ : ℝ} (h₁₂ : τ₁ < τ₂)
    (h₂₃ : τ₂ < τ₃) :
    ConcaveOn ℝ Set.univ (quadSpline3 β₀ β₁ β₂ β₃ β₄ β₅ τ₁ τ₂ τ₃) ↔
      β₂ ≤ 0 ∧ β₂ + β₃ ≤ 0 ∧ β₂ + β₃ + β₄ ≤ 0 ∧ β₂ + β₃ + β₄ + β₅ ≤ 0 := by
  set f := quadSpline3 β₀ β₁ β₂ β₃ β₄ β₅ τ₁ τ₂ τ₃
  set g := linSpline3 β₁ (2 * β₂) (2 * β₃) (2 * β₄) (2 * β₅) τ₁ τ₂ τ₃
  have hd : deriv f = g := funext fun x => (ex_quad3_hasDerivAt β₀ β₁ β₂ β₃ β₄ β₅ τ₁ τ₂ τ₃ x).deriv
  have hdiff : Differentiable ℝ f := fun x =>
    (ex_quad3_hasDerivAt β₀ β₁ β₂ β₃ β₄ β₅ τ₁ τ₂ τ₃ x).differentiableAt
  have hneg : (fun x => -g x) = linSpline3 (-β₁) (-(2 * β₂)) (-(2 * β₃)) (-(2 * β₄))
      (-(2 * β₅)) τ₁ τ₂ τ₃ := by
    funext x; simp only [g, linSpline3]; ring
  have hiff : ConcaveOn ℝ Set.univ f ↔ Antitone g := by
    constructor
    · intro hc x y hxy
      have := hc.antitoneOn_deriv (fun x _ => hdiff x) (Set.mem_univ x) (Set.mem_univ y) hxy
      rwa [hd] at this
    · intro ha
      exact AntitoneOn.concaveOn_of_deriv convex_univ hdiff.continuous.continuousOn
        hdiff.differentiableOn (by rw [interior_univ, hd]; exact ha.antitoneOn _)
  rw [hiff]
  constructor
  · intro ha
    have hm : Monotone fun x => -g x := fun x y h => neg_le_neg (ha h)
    rw [hneg, exercise_20_2 _ _ _ _ _ h₁₂ h₂₃] at hm
    obtain ⟨a, b, c, d⟩ := hm
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, c, d⟩ x y hxy
    have hm : Monotone fun x => -g x := by
      rw [hneg, exercise_20_2 _ _ _ _ _ h₁₂ h₂₃]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact neg_le_neg_iff.mp (hm hxy)

/-- Hansen, Exercise 20.4, p. 743 (misprint): the printed "quadratic spline"
`β₀ + β₁x + β₂x³ + ⋯` is not piecewise quadratic: with `β₂ = 1` and the other coefficients zero
it equals `x³` left of `τ₁`, which no quadratic matches there. -/
theorem exercise_20_4_printed_false (τ₁ : ℝ) :
    ¬ ∃ a b c : ℝ, ∀ x < τ₁, x ^ 3 = a + b * x + c * x ^ 2 := by
  rintro ⟨a, b, c, h⟩
  have h0 := h (τ₁ - 1) (by linarith)
  have h1 := h (τ₁ - 2) (by linarith)
  have h2 := h (τ₁ - 3) (by linarith)
  have h3 := h (τ₁ - 4) (by linarith)
  nlinarith [h0, h1, h2, h3]

/-- Hansen, Exercise 20.5, p. 743: the design row of the one-knot linear spline,
`(1, x, (x − τ)1{x ≥ τ})`. -/
noncomputable def ex5Row (τ x : ℝ) : Fin 3 → ℝ := ![1, x, truncPow 1 τ x]

/-- **Exercise 20.5** (Hansen, p. 743): a knot above every observation gives a zero regressor,
so `X′X` is singular and the coefficient on it is not identified. -/
theorem exercise_20_5_below {n : ℕ} (τ : ℝ) (xs : Fin n → ℝ) (h : ∀ i, xs i < τ) :
    ((seriesDesign (ex5Row τ) xs)ᵀ * seriesDesign (ex5Row τ) xs).det = 0 := by
  rw [← exists_mulVec_eq_zero_iff]
  refine ⟨![0, 0, 1], by simp, ?_⟩
  have hX : seriesDesign (ex5Row τ) xs *ᵥ ![0, 0, 1] = 0 := by
    funext i
    simp [seriesDesign, ex5Row, mulVec, dotProduct, Fin.sum_univ_three, truncPow,
      not_le.mpr (h i)]
  rw [← mulVec_mulVec, hX, mulVec_zero]

/-- **Exercise 20.5** (Hansen, p. 743): a knot below every observation makes
`(x − τ)1{x ≥ τ} = x − τ` collinear with the constant and `x`, so `X′X` is singular. -/
theorem exercise_20_5_above {n : ℕ} (τ : ℝ) (xs : Fin n → ℝ) (h : ∀ i, τ ≤ xs i) :
    ((seriesDesign (ex5Row τ) xs)ᵀ * seriesDesign (ex5Row τ) xs).det = 0 := by
  rw [← exists_mulVec_eq_zero_iff]
  refine ⟨![τ, -1, 1], fun h0 => by simpa using congrFun h0 2, ?_⟩
  have hX : seriesDesign (ex5Row τ) xs *ᵥ ![τ, -1, 1] = 0 := by
    funext i
    simp only [seriesDesign, ex5Row, mulVec, dotProduct, Fin.sum_univ_three, truncPow, h i,
      ↓reduceIte, pow_one, Pi.zero_apply]
    simp
    ring
  rw [← mulVec_mulVec, hX, mulVec_zero]

/-- Hansen, Exercise 20.6, p. 744: the derivative basis
`a_K(x) = X_K′(x) = (0, 1, 2x, …, (K − 1)x^{K−2})`. -/
noncomputable def derivBasis (K : ℕ) (x : ℝ) : Fin K → ℝ :=
  fun j => (j : ℝ) * x ^ ((j : ℕ) - 1)

/-- **Exercise 20.6** (Hansen, p. 744): (a)–(b) the derivative estimator is
`m̂_K′(x) = Σⱼ jβ̂ⱼx^{j−1} = a_K(x)′β̂`, a linear function of the coefficient estimates, so
Theorem 20.8 applies with `a_K = X_K′(x)`. -/
theorem exercise_20_6 (K : ℕ) (β : Fin K → ℝ) (x : ℝ) :
    HasDerivAt (fun y => powerBasis K y ⬝ᵥ β) (derivBasis K x ⬝ᵥ β) x := by
  simp only [dotProduct, powerBasis, derivBasis]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have := (hasDerivAt_pow (j : ℕ) x).mul_const (β j)
  simpa using this

/-- Hansen, Exercise 20.7, p. 744 (proof step): least squares is linear in `Y`. -/
theorem ex_olsCoef_smul {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) (c : ℝ) (y : m → ℝ) : olsCoef X (c • y) = c • olsCoef X y := by
  simp only [olsCoef, mulVec_smul]

/-- **Exercise 20.7** (Hansen, p. 744): rescaling `Y` by `c` multiplies `CV(K)` by `c²`. -/
theorem exercise_20_7_y {S : Type*} {n K : ℕ} (b : S → Fin K → ℝ) (xs : Fin n → S)
    (c : ℝ) (y : Fin n → ℝ) : cvK b xs (c • y) = c ^ 2 * cvK b xs y := by
  unfold cvK
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Hansen.LeastSquaresAlgebra.looResid, Hansen.LeastSquaresAlgebra.looCoef]
  have : (fun j : {j // j ≠ i} => (c • y) j.1) = c • fun j : {j // j ≠ i} => y j.1 := rfl
  rw [this, ex_olsCoef_smul, dotProduct_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- **Exercise 20.7** (Hansen, p. 744): for a polynomial regression, rescaling `X` by `c ≠ 0`
does not change `CV(K)` (the regressors become `D X_K` with `D = diag(cʲ)` nonsingular). -/
theorem exercise_20_7_x {n K : ℕ} (xs : Fin n → ℝ)
    (hX : ((seriesDesign (powerBasis K) xs)ᵀ * seriesDesign (powerBasis K) xs).det ≠ 0)
    (hi : ∀ i, leverage (seriesDesign (powerBasis K) xs) i < 1) {c : ℝ} (hc : c ≠ 0)
    (y : Fin n → ℝ) : cvK (powerBasis K) (fun i => c * xs i) y = cvK (powerBasis K) xs y := by
  set D : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal fun j => c ^ (j : ℕ)
  have hD : D.det ≠ 0 := by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ hc
  have hb : seriesDesign (powerBasis K) (fun i => c * xs i) =
      seriesDesign (fun x => D *ᵥ powerBasis K x) xs := by
    ext i j
    simp [seriesDesign, powerBasis, D, mulVec_diagonal, mul_pow]
  have hX' : ((seriesDesign (fun x => D *ᵥ powerBasis K x) xs)ᵀ *
      seriesDesign (fun x => D *ᵥ powerBasis K x) xs).det ≠ 0 := by
    rw [sls_design_reparam, transpose_mul, show Dᵀᵀ = D from transpose_transpose D]
    rw [show D * (seriesDesign (powerBasis K) xs)ᵀ * (seriesDesign (powerBasis K) xs * Dᵀ) =
      D * ((seriesDesign (powerBasis K) xs)ᵀ * seriesDesign (powerBasis K) xs) * Dᵀ by
        simp only [Matrix.mul_assoc]]
    rw [det_mul, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero hD hX) hD
  have hi' : ∀ i, leverage (seriesDesign (fun x => D *ᵥ powerBasis K x) xs) i < 1 := fun i => by
    rw [sls_leverage_reparam D hD]; exact hi i
  have hcv : cvK (powerBasis K) (fun i => c * xs i) y =
      cvK (fun x => D *ᵥ powerBasis K x) xs y := by
    unfold cvK; rw [hb]
  rw [hcv, eq_20_30 _ _ hX' y hi', eq_20_30 _ _ hX y hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sls_resid_reparam D hD _ _ hX, sls_leverage_reparam D hD]

/-- **Exercise 20.7** (Hansen, p. 744): multiplying `CV` by `c² > 0` does not change which `K`
minimises it. -/
theorem exercise_20_7_argmin {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    c ^ 2 * a ≤ c ^ 2 * b ↔ a ≤ b :=
  mul_le_mul_iff_of_pos_left (by positivity)

/-- **Exercise 20.8(a)** (Hansen, p. 744): in the NPIV approximating equation (20.35),
`e_K = e + r_K(X)` with `E[e | Z] = 0`, so `E[e_K | Z] = E[r_K(X) | Z]`, which is not zero in
general. -/
theorem exercise_20_8_a {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (mZ : MeasurableSpace Ω) {e r : Ω → ℝ} (he : Integrable e P) (hr : Integrable r P)
    (hz : P[e | mZ] =ᵐ[P] 0) : P[e + r | mZ] =ᵐ[P] P[r | mZ] := by
  filter_upwards [condExp_add he hr mZ, hz] with ω h1 h2
  rw [h1, Pi.add_apply, h2, Pi.zero_apply, zero_add]

/-- **Exercise 20.8(b)** (Hansen, p. 744): with `L = K` and `A = E[Z_K X_K′]` nonsingular,
`β_K = A⁻¹E[Z_K Y]` gives `E[Z_K e_K] = E[Z_K Y] − Aβ_K = 0`. -/
theorem exercise_20_8_b {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (hA : A.det ≠ 0)
    (c : Fin K → ℝ) : c - A *ᵥ (A⁻¹ *ᵥ c) = 0 := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), one_mulVec, sub_self]

/-- **Exercise 20.8(c)** (Hansen, p. 744): with `L > K` the `L` moment conditions
`E[Z_L e_K] = E[Z_L Y] − E[Z_L X_K′]β = 0` need not have a solution: `L = 2`, `K = 1`,
`E[Z X′] = (1, 0)′`, `E[Z Y] = (0, 1)′`. -/
theorem exercise_20_8_c :
    ¬ ∃ β : Fin 1 → ℝ, (![0, 1] : Fin 2 → ℝ) - (Matrix.of ![![1], ![0]]) *ᵥ β = 0 := by
  rintro ⟨β, h⟩
  have := congrFun h 1
  simp [dotProduct] at this

end Hansen.SeriesRegression

set_option linter.style.longLine false
#print axioms Hansen.SeriesRegression.seriesFn
#print axioms Hansen.SeriesRegression.powerBasis
#print axioms Hansen.SeriesRegression.deltaStar
#print axioms Hansen.SeriesRegression.deltaStar_nonneg
#print axioms Hansen.SeriesRegression.deltaStar_le
#print axioms Hansen.SeriesRegression.basics_exists_le_deltaStar_add
#print axioms Hansen.SeriesRegression.basics_powerBasis_dot_eq_eval
#print axioms Hansen.SeriesRegression.basics_exists_powerBasis_of_natDegree_lt
#print axioms Hansen.SeriesRegression.basics_deltaStar_powerBasis_le
#print axioms Hansen.SeriesRegression.truncPow
#print axioms Hansen.SeriesRegression.splineBasis
#print axioms Hansen.SeriesRegression.uniformKnots
#print axioms Hansen.SeriesRegression.jacksonOmega
#print axioms Hansen.SeriesRegression.jackson_omega_nonneg
#print axioms Hansen.SeriesRegression.jackson_omega_le
#print axioms Hansen.SeriesRegression.jackson_abs_sub_le_omega
#print axioms Hansen.SeriesRegression.jackson_omega_mono
#print axioms Hansen.SeriesRegression.jackson_omega_zero
#print axioms Hansen.SeriesRegression.jackson_omega_add_le
#print axioms Hansen.SeriesRegression.jackson_omega_nsmul_le
#print axioms Hansen.SeriesRegression.jackson_omega_mul_le
#print axioms Hansen.SeriesRegression.jackson_omega_tendsto_zero
#print axioms Hansen.SeriesRegression.jackson_omega_le_of_hasDerivWithinAt
#print axioms Hansen.SeriesRegression.jackson_omega_le_mul_derivWithin
#print axioms Hansen.SeriesRegression.jacksonConst
#print axioms Hansen.SeriesRegression.jackson_lipschitz
#print axioms Hansen.SeriesRegression.jackson_deriv_step
#print axioms Hansen.SeriesRegression.jackson_rate
#print axioms Hansen.SeriesRegression.theorem_20_1_poly
#print axioms Hansen.SeriesRegression.eq_20_7_tendsto
#print axioms Hansen.SeriesRegression.eq_20_7
#print axioms Hansen.SeriesRegression.splapxIsSpline
#print axioms Hansen.SeriesRegression.splapx_splineBasis_dot
#print axioms Hansen.SeriesRegression.splapx_deltaStar_le
#print axioms Hansen.SeriesRegression.splapx_isSpline_congr
#print axioms Hansen.SeriesRegression.splapx_isSpline_zero
#print axioms Hansen.SeriesRegression.splapx_isSpline_add
#print axioms Hansen.SeriesRegression.splapx_isSpline_const_mul
#print axioms Hansen.SeriesRegression.splapx_isSpline_sum
#print axioms Hansen.SeriesRegression.splapx_isSpline_poly
#print axioms Hansen.SeriesRegression.splapx_isSpline_knot
#print axioms Hansen.SeriesRegression.splapx_uniformKnots_eq
#print axioms Hansen.SeriesRegression.splapx_isSpline_truncPow_of_le
#print axioms Hansen.SeriesRegression.splapx_isSpline_truncPow_of_ge
#print axioms Hansen.SeriesRegression.splapx_isSpline_grid
#print axioms Hansen.SeriesRegression.splapx_fwdDiff_congr
#print axioms Hansen.SeriesRegression.splapx_fwdDiff_truncPow_of_lt
#print axioms Hansen.SeriesRegression.splapx_fwdDiff_truncPow_of_le
#print axioms Hansen.SeriesRegression.splapxB
#print axioms Hansen.SeriesRegression.splapx_B_of_neg
#print axioms Hansen.SeriesRegression.splapx_B_of_ge
#print axioms Hansen.SeriesRegression.splapx_abs_B_le
#print axioms Hansen.SeriesRegression.splapx_B_shift
#print axioms Hansen.SeriesRegression.splapx_B_sum
#print axioms Hansen.SeriesRegression.splapx_zeroth_zero
#print axioms Hansen.SeriesRegression.splapxConst
#print axioms Hansen.SeriesRegression.splapx_one_le_const
#print axioms Hansen.SeriesRegression.splapx_truncPow_scale
#print axioms Hansen.SeriesRegression.splapx_isSpline_B
#print axioms Hansen.SeriesRegression.splapx_zeroth_pos
#print axioms Hansen.SeriesRegression.splapx_zeroth
#print axioms Hansen.SeriesRegression.splapx_truncPow_hasDerivWithinAt_Ici
#print axioms Hansen.SeriesRegression.splapx_truncPow_continuous
#print axioms Hansen.SeriesRegression.splapx_truncPow_hasDerivAt
#print axioms Hansen.SeriesRegression.splapx_truncPow_contDiff
#print axioms Hansen.SeriesRegression.splapx_antideriv
#print axioms Hansen.SeriesRegression.splapx_omega_le_of_right_deriv
#print axioms Hansen.SeriesRegression.splapx_deriv_step
#print axioms Hansen.SeriesRegression.splapx_first_order
#print axioms Hansen.SeriesRegression.splapx_rate
#print axioms Hansen.SeriesRegression.theorem_20_1_spline
#print axioms Hansen.SeriesRegression.theorem_20_1_linear_spline
#print axioms Hansen.SeriesRegression.linSpline1
#print axioms Hansen.SeriesRegression.spline_linear_left
#print axioms Hansen.SeriesRegression.spline_linear_right
#print axioms Hansen.SeriesRegression.spline_linear_continuous
#print axioms Hansen.SeriesRegression.spline_linear_slope_left
#print axioms Hansen.SeriesRegression.spline_linear_slope_right
#print axioms Hansen.SeriesRegression.linSpline2Printed
#print axioms Hansen.SeriesRegression.spline_two_knot_printed_false
#print axioms Hansen.SeriesRegression.spline_two_knot_continuous
#print axioms Hansen.SeriesRegression.quadSpline1
#print axioms Hansen.SeriesRegression.spline_quadratic_hasDerivAt
#print axioms Hansen.SeriesRegression.spline_quadratic_deriv_at_knot
#print axioms Hansen.SeriesRegression.spline_quadratic_second_left
#print axioms Hansen.SeriesRegression.spline_quadratic_second_right
#print axioms Hansen.SeriesRegression.spline_card
#print axioms Hansen.SeriesRegression.spline_contDiff
#print axioms Hansen.SeriesRegression.orth_legendre
#print axioms Hansen.SeriesRegression.orth_legendre_eq_ni
#print axioms Hansen.SeriesRegression.orth_legendre_eval_one
#print axioms Hansen.SeriesRegression.orth_legendre_eval_neg_one
#print axioms Hansen.SeriesRegression.orth_iterate_derivative_gen_mul
#print axioms Hansen.SeriesRegression.orth_derivative_gen_succ
#print axioms Hansen.SeriesRegression.orth_derivative_two_gen
#print axioms Hansen.SeriesRegression.orth_gen_deriv_A
#print axioms Hansen.SeriesRegression.orth_gen_deriv_B
#print axioms Hansen.SeriesRegression.orth_gen_ode
#print axioms Hansen.SeriesRegression.orth_legendre_deriv_succ
#print axioms Hansen.SeriesRegression.orth_legendre_deriv_succ_succ
#print axioms Hansen.SeriesRegression.orth_legendre_bonnet
#print axioms Hansen.SeriesRegression.orth_legendre_recurrence
#print axioms Hansen.SeriesRegression.orth_legendre_zero
#print axioms Hansen.SeriesRegression.orth_legendre_one
#print axioms Hansen.SeriesRegression.orth_legendre_two
#print axioms Hansen.SeriesRegression.orth_legendre_three
#print axioms Hansen.SeriesRegression.orth_legendre_ode
#print axioms Hansen.SeriesRegression.orth_legendre_energy_deriv
#print axioms Hansen.SeriesRegression.orth_legendre_abs_le_one
#print axioms Hansen.SeriesRegression.orth_legendre_natDegree_le
#print axioms Hansen.SeriesRegression.orth_legendre_integral_mul_low
#print axioms Hansen.SeriesRegression.orth_legendre_orthogonal
#print axioms Hansen.SeriesRegression.orth_legendre_norm_step
#print axioms Hansen.SeriesRegression.orth_legendre_sq_integral
#print axioms Hansen.SeriesRegression.orth_legendre_coeff_self_pos
#print axioms Hansen.SeriesRegression.orth_legendreMatrix
#print axioms Hansen.SeriesRegression.orth_legendreMatrix_mulVec
#print axioms Hansen.SeriesRegression.orth_legendreMatrix_lowerTriangular
#print axioms Hansen.SeriesRegression.orth_legendreMatrix_det_pos
#print axioms Hansen.SeriesRegression.orth_hermite
#print axioms Hansen.SeriesRegression.orth_hermite_succ
#print axioms Hansen.SeriesRegression.orth_hermite_zero
#print axioms Hansen.SeriesRegression.orth_hermite_one
#print axioms Hansen.SeriesRegression.orth_hermite_two
#print axioms Hansen.SeriesRegression.orth_hermite_three
#print axioms Hansen.SeriesRegression.orth_hermite_derivative
#print axioms Hansen.SeriesRegression.orth_hermite_recurrence_succ
#print axioms Hansen.SeriesRegression.orth_hermite_recurrence
#print axioms Hansen.SeriesRegression.orth_ni_hermite_succ
#print axioms Hansen.SeriesRegression.orth_ni_hermite_eq
#print axioms Hansen.SeriesRegression.orth_ni_hermite_orthogonal
#print axioms Hansen.SeriesRegression.orth_hermite_orthogonal
#print axioms Hansen.SeriesRegression.orth_factorial_two_mul
#print axioms Hansen.SeriesRegression.orth_hermite_formula
#print axioms Hansen.SeriesRegression.orth_hermite_printed
#print axioms Hansen.SeriesRegression.orth_hermite_formula_printed_false
#print axioms Hansen.SeriesRegression.orth_laguerre
#print axioms Hansen.SeriesRegression.orth_laguerre_eval
#print axioms Hansen.SeriesRegression.orth_laguerre_coeff
#print axioms Hansen.SeriesRegression.orth_laguerre_X_deriv
#print axioms Hansen.SeriesRegression.orth_laguerre_deriv_succ
#print axioms Hansen.SeriesRegression.orth_laguerre_recurrence_succ
#print axioms Hansen.SeriesRegression.orth_laguerre_recurrence
#print axioms Hansen.SeriesRegression.orth_laguerre_zero_one
#print axioms Hansen.SeriesRegression.orth_laguerre_two
#print axioms Hansen.SeriesRegression.orth_laguerre_three
#print axioms Hansen.SeriesRegression.orth_lagOp_iterate
#print axioms Hansen.SeriesRegression.orth_laguerre_eq_ni
#print axioms Hansen.SeriesRegression.orth_laguerre_orthogonal
#print axioms Hansen.SeriesRegression.zetaSq
#print axioms Hansen.SeriesRegression.zeta
#print axioms Hansen.SeriesRegression.zetaSup
#print axioms Hansen.SeriesRegression.eq_20_16
#print axioms Hansen.SeriesRegression.eq_20_17
#print axioms Hansen.SeriesRegression.regb_zetaSq_nonneg
#print axioms Hansen.SeriesRegression.regb_zeta_sq
#print axioms Hansen.SeriesRegression.regb_cauchySchwarz
#print axioms Hansen.SeriesRegression.regb_christoffel
#print axioms Hansen.SeriesRegression.regb_christoffel_eq
#print axioms Hansen.SeriesRegression.regb_qXX_mulVec
#print axioms Hansen.SeriesRegression.regb_zetaSq_mulVec
#print axioms Hansen.SeriesRegression.regb_zeta_mulVec
#print axioms Hansen.SeriesRegression.regb_integral_zetaSq
#print axioms Hansen.SeriesRegression.regb_one_le_zeta
#print axioms Hansen.SeriesRegression.regb_uniform
#print axioms Hansen.SeriesRegression.regb_uniform_isProbabilityMeasure
#print axioms Hansen.SeriesRegression.regb_integral_uniform
#print axioms Hansen.SeriesRegression.regb_uniform_ae_mem
#print axioms Hansen.SeriesRegression.regb_memLp_of_continuous
#print axioms Hansen.SeriesRegression.regb_legendreONB
#print axioms Hansen.SeriesRegression.regb_legendreONBMatrix
#print axioms Hansen.SeriesRegression.regb_legendreONB_eq_mulVec
#print axioms Hansen.SeriesRegression.regb_legendreONBMatrix_isUnit
#print axioms Hansen.SeriesRegression.regb_qXX_legendreONB
#print axioms Hansen.SeriesRegression.regb_memLp_powerBasis_uniform
#print axioms Hansen.SeriesRegression.regb_zetaSq_powerBasis_uniform
#print axioms Hansen.SeriesRegression.regb_sum_odd
#print axioms Hansen.SeriesRegression.regb_zetaSq_powerBasis_uniform_le
#print axioms Hansen.SeriesRegression.regb_zeta_powerBasis_uniform_le
#print axioms Hansen.SeriesRegression.regb_zeta_powerBasis_uniform_one
#print axioms Hansen.SeriesRegression.regb_zetaSup_powerBasis_uniform
#print axioms Hansen.SeriesRegression.regb_nikolskii
#print axioms Hansen.SeriesRegression.regb_nikolskii_Icc
#print axioms Hansen.SeriesRegression.theorem_20_3_poly
#print axioms Hansen.SeriesRegression.theorem_20_3_poly_sup
#print axioms Hansen.SeriesRegression.regb_theorem_20_3_poly_uniform
#print axioms Hansen.SeriesRegression.seriesDesign
#print axioms Hansen.SeriesRegression.seriesEst
#print axioms Hansen.SeriesRegression.sls_design_reparam
#print axioms Hansen.SeriesRegression.sls_seriesEst_reparam
#print axioms Hansen.SeriesRegression.sls_resid_reparam
#print axioms Hansen.SeriesRegression.sls_leverage_reparam
#print axioms Hansen.SeriesRegression.qHatK
#print axioms Hansen.SeriesRegression.wHatK
#print axioms Hansen.SeriesRegression.sls_equivalent_kernel
#print axioms Hansen.SeriesRegression.eq_20_29
#print axioms Hansen.SeriesRegression.cvK
#print axioms Hansen.SeriesRegression.eq_20_30
#print axioms Hansen.SeriesRegression.sls_homoskedastic_variance
#print axioms Hansen.SeriesRegression.asy_sampleGram
#print axioms Hansen.SeriesRegression.asy_sampleMean_sq
#print axioms Hansen.SeriesRegression.asy_fnorm_sq
#print axioms Hansen.SeriesRegression.asy_frobenius_bound
#print axioms Hansen.SeriesRegression.asy_tendstoInMeasure_of_moment
#print axioms Hansen.SeriesRegression.asy_qXX_inv_isHermitian
#print axioms Hansen.SeriesRegression.asy_qInvSqrt
#print axioms Hansen.SeriesRegression.asy_qHat
#print axioms Hansen.SeriesRegression.asy_qTilde
#print axioms Hansen.SeriesRegression.asy_qInvSqrt_props
#print axioms Hansen.SeriesRegression.asy_qTilde_eq
#print axioms Hansen.SeriesRegression.asy_qInvSqrt_dot
#print axioms Hansen.SeriesRegression.asy_measurable_mulVec
#print axioms Hansen.SeriesRegression.asy_qTilde_frobenius
#print axioms Hansen.SeriesRegression.theorem_20_4
#print axioms Hansen.SeriesRegression.asy_snorm_nonneg
#print axioms Hansen.SeriesRegression.asy_vnorm_mulVec_le
#print axioms Hansen.SeriesRegression.asy_inv_bound
#print axioms Hansen.SeriesRegression.asy_abs_eigenvalue_sub_one_le
#print axioms Hansen.SeriesRegression.asy_lambdaMax
#print axioms Hansen.SeriesRegression.asy_lambda_sub_one_le
#print axioms Hansen.SeriesRegression.asy_lambdaMax_inv
#print axioms Hansen.SeriesRegression.asy_qTilde_isHermitian
#print axioms Hansen.SeriesRegression.asy_qTilde_inv_isHermitian
#print axioms Hansen.SeriesRegression.asy_tendstoInMeasure_of_control
#print axioms Hansen.SeriesRegression.asy_small_ratio
#print axioms Hansen.SeriesRegression.theorem_20_5
#print axioms Hansen.SeriesRegression.theorem_20_5_lambda
#print axioms Hansen.SeriesRegression.asy_theorem_20_5_of_rate
#print axioms Hansen.SeriesRegression.asy_qXX_isHermitian
#print axioms Hansen.SeriesRegression.asy_Assumption201
#print axioms Hansen.SeriesRegression.asy_uniformSample
#print axioms Hansen.SeriesRegression.asy_uniformSample_props
#print axioms Hansen.SeriesRegression.asy_measurable_powerBasis
#print axioms Hansen.SeriesRegression.asy_qXX_powerBasis_uniform_posDef
#print axioms Hansen.SeriesRegression.asy_Kn
#print axioms Hansen.SeriesRegression.asy_Kn_rate
#print axioms Hansen.SeriesRegression.asy_theorem_20_4_uniform
#print axioms Hansen.SeriesRegression.asy_assumption201_legendre
#print axioms Hansen.SeriesRegression.asy_betaHat
#print axioms Hansen.SeriesRegression.asy_score
#print axioms Hansen.SeriesRegression.asy_rK
#print axioms Hansen.SeriesRegression.asy_deltaSq
#print axioms Hansen.SeriesRegression.asy_delta
#print axioms Hansen.SeriesRegression.asy_ise
#print axioms Hansen.SeriesRegression.asy_deltaSq_nonneg
#print axioms Hansen.SeriesRegression.asy_delta_sq
#print axioms Hansen.SeriesRegression.eq_20_43
#print axioms Hansen.SeriesRegression.eq_20_44
#print axioms Hansen.SeriesRegression.asy_deltaSq_le_ise
#print axioms Hansen.SeriesRegression.eq_20_14
#print axioms Hansen.SeriesRegression.theorem_20_2
#print axioms Hansen.SeriesRegression.theorem_20_2_spline
#print axioms Hansen.SeriesRegression.asy_qHat_mulVec
#print axioms Hansen.SeriesRegression.asy_qHat_betaHat_sub
#print axioms Hansen.SeriesRegression.eq_20_45
#print axioms Hansen.SeriesRegression.asy_measurable_dot
#print axioms Hansen.SeriesRegression.asy_measurable_rK
#print axioms Hansen.SeriesRegression.asy_memLp_comp
#print axioms Hansen.SeriesRegression.eq_20_46
#print axioms Hansen.SeriesRegression.asy_measurable_zetaSq
#print axioms Hansen.SeriesRegression.asy_zetaSq_moments
#print axioms Hansen.SeriesRegression.asy_tendstoInMeasure_of_dom
#print axioms Hansen.SeriesRegression.asy_isOpOne_of_dom
#print axioms Hansen.SeriesRegression.asy_ise_sub_le
#print axioms Hansen.SeriesRegression.theorem_20_6
#print axioms Hansen.SeriesRegression.asy_theorem_20_6_of_rate
#print axioms Hansen.SeriesRegression.theorem_20_7
#print axioms Hansen.SeriesRegression.theorem_20_2_linear_spline
#print axioms Hansen.SeriesRegression.asy_isOp_mono
#print axioms Hansen.SeriesRegression.theorem_20_7_rate
#print axioms Hansen.SeriesRegression.asy_iseRate
#print axioms Hansen.SeriesRegression.asy_iseRate_sub
#print axioms Hansen.SeriesRegression.asy_optimal_K
#print axioms Hansen.SeriesRegression.asy_optimal_rate
#print axioms Hansen.SeriesRegression.asy_optimal_K_double
#print axioms Hansen.SeriesRegression.asy_optimal_K_mul32
#print axioms Hansen.SeriesRegression.asy_figure_20_5
#print axioms Hansen.SeriesRegression.asy_uniformPairs
#print axioms Hansen.SeriesRegression.asy_uniformPairs_props
#print axioms Hansen.SeriesRegression.asy_theorem_20_7_uniform
#print axioms Hansen.SeriesRegression.asy_projCoef_Y
#print axioms Hansen.SeriesRegression.norm_omegaK
#print axioms Hansen.SeriesRegression.norm_VK
#print axioms Hansen.SeriesRegression.norm_qXX_inv_transpose
#print axioms Hansen.SeriesRegression.norm_coord_sq_le
#print axioms Hansen.SeriesRegression.norm_quad_inv
#print axioms Hansen.SeriesRegression.norm_integrable_entry
#print axioms Hansen.SeriesRegression.norm_VK_eq
#print axioms Hansen.SeriesRegression.norm_integral_W_sq
#print axioms Hansen.SeriesRegression.eq_20_52
#print axioms Hansen.SeriesRegression.norm_linear_functional
#print axioms Hansen.SeriesRegression.norm_measurable_inv
#print axioms Hansen.SeriesRegression.norm_fnorm_sub_comm
#print axioms Hansen.SeriesRegression.norm_snorm_le_add
#print axioms Hansen.SeriesRegression.norm_continuous_snorm
#print axioms Hansen.SeriesRegression.norm_Assumption202
#print axioms Hansen.SeriesRegression.norm_sigmaBar
#print axioms Hansen.SeriesRegression.norm_indep_integral
#print axioms Hansen.SeriesRegression.norm_indep_mean_zero
#print axioms Hansen.SeriesRegression.norm_indep_sq_le
#print axioms Hansen.SeriesRegression.norm_split_sample
#print axioms Hansen.SeriesRegression.norm_condVar_sum
#print axioms Hansen.SeriesRegression.norm_W_sq_le
#print axioms Hansen.SeriesRegression.norm_V_facts
#print axioms Hansen.SeriesRegression.norm_lind_pt
#print axioms Hansen.SeriesRegression.norm_clt
#print axioms Hansen.SeriesRegression.norm_qHatv
#print axioms Hansen.SeriesRegression.norm_qHat_eq
#print axioms Hansen.SeriesRegression.norm_qTv_eq
#print axioms Hansen.SeriesRegression.norm_inv_sandwich
#print axioms Hansen.SeriesRegression.norm_det_bound
#print axioms Hansen.SeriesRegression.norm_tendstoInMeasure_of_trunc
#print axioms Hansen.SeriesRegression.norm_measurable_mulVec'
#print axioms Hansen.SeriesRegression.norm_measurable_dot_const
#print axioms Hansen.SeriesRegression.norm_measurable_qHatv
#print axioms Hansen.SeriesRegression.norm_48_identity
#print axioms Hansen.SeriesRegression.norm_term_48
#print axioms Hansen.SeriesRegression.norm_score_split
#print axioms Hansen.SeriesRegression.norm_decomp
#print axioms Hansen.SeriesRegression.norm_scale
#print axioms Hansen.SeriesRegression.norm_term_49
#print axioms Hansen.SeriesRegression.norm_measurable_betaHat
#print axioms Hansen.SeriesRegression.theorem_20_8
#print axioms Hansen.SeriesRegression.theorem_20_8_functional
#print axioms Hansen.SeriesRegression.norm_theorem_20_8_of_rate
#print axioms Hansen.SeriesRegression.theorem_20_9
#print axioms Hansen.SeriesRegression.norm_homoskedastic_V
#print axioms Hansen.SeriesRegression.eq_20_56
#print axioms Hansen.SeriesRegression.eq_20_57
#print axioms Hansen.SeriesRegression.theorem_20_10
#print axioms Hansen.SeriesRegression.norm_uX
#print axioms Hansen.SeriesRegression.norm_ue
#print axioms Hansen.SeriesRegression.norm_uniform_moments
#print axioms Hansen.SeriesRegression.norm_uniform_instance
#print axioms Hansen.SeriesRegression.npiv_moment_expand
#print axioms Hansen.SeriesRegression.npivGamma
#print axioms Hansen.SeriesRegression.npiv_gamma_lowerTriangular
#print axioms Hansen.SeriesRegression.npiv_gamma_det
#print axioms Hansen.SeriesRegression.npiv_gamma_three
#print axioms Hansen.SeriesRegression.npivOp
#print axioms Hansen.SeriesRegression.NpivClass
#print axioms Hansen.SeriesRegression.prop_20_1
#print axioms Hansen.SeriesRegression.npivUnifDens
#print axioms Hansen.SeriesRegression.npiv_op_unif
#print axioms Hansen.SeriesRegression.npiv_periodic_null
#print axioms Hansen.SeriesRegression.npiv_sin_pi_null
#print axioms Hansen.SeriesRegression.npiv_not_complete
#print axioms Hansen.SeriesRegression.npiv_sin_div_pi_printed_false
#print axioms Hansen.SeriesRegression.npiv_rsq
#print axioms Hansen.SeriesRegression.npiv_rate_balance
#print axioms Hansen.SeriesRegression.npiv_rate_slower
#print axioms Hansen.SeriesRegression.npiv_partially_linear_not_identified
#print axioms Hansen.SeriesRegression.ex1Model
#print axioms Hansen.SeriesRegression.exercise_20_1
#print axioms Hansen.SeriesRegression.linSpline3
#print axioms Hansen.SeriesRegression.ex_tp_incr
#print axioms Hansen.SeriesRegression.ex_lin3_sub
#print axioms Hansen.SeriesRegression.ex_tp_sub_of_le
#print axioms Hansen.SeriesRegression.exercise_20_2
#print axioms Hansen.SeriesRegression.ex_tp_convex
#print axioms Hansen.SeriesRegression.exercise_20_3
#print axioms Hansen.SeriesRegression.quadSpline3
#print axioms Hansen.SeriesRegression.ex_quad3_hasDerivAt
#print axioms Hansen.SeriesRegression.exercise_20_4
#print axioms Hansen.SeriesRegression.exercise_20_4_printed_false
#print axioms Hansen.SeriesRegression.ex5Row
#print axioms Hansen.SeriesRegression.exercise_20_5_below
#print axioms Hansen.SeriesRegression.exercise_20_5_above
#print axioms Hansen.SeriesRegression.derivBasis
#print axioms Hansen.SeriesRegression.exercise_20_6
#print axioms Hansen.SeriesRegression.ex_olsCoef_smul
#print axioms Hansen.SeriesRegression.exercise_20_7_y
#print axioms Hansen.SeriesRegression.exercise_20_7_x
#print axioms Hansen.SeriesRegression.exercise_20_7_argmin
#print axioms Hansen.SeriesRegression.exercise_20_8_a
#print axioms Hansen.SeriesRegression.exercise_20_8_b
#print axioms Hansen.SeriesRegression.exercise_20_8_c
