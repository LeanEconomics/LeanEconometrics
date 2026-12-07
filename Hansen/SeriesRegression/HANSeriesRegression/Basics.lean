/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators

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
