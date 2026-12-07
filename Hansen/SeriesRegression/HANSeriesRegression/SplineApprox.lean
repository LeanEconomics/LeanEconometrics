/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANSeriesRegression.Jackson
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.Deriv.Shift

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
