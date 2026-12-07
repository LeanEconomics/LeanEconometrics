# Corrections and departures: Hansen Chapter 20

Bruce E. Hansen, *Econometrics* (2022), Chapter 20, Series Regression. Each item states what the
book says, what is proved, and the Lean names (relative to `Hansen.SeriesRegression`). Printed
errors were checked on the page images.

## Printed errors

1. **§20.5, p. 711: the linear spline with two knots** is printed
   `β₀ + β₁x + β₂(x − τ₁)1{x ≥ τ₂} + β₃(x − τ₂)1{x ≥ τ₂}`. With the indicator `1{x ≥ τ₂}` on the
   first truncated term the function jumps at `τ₂` and is not a linear spline. The intended term
   is `β₂(x − τ₁)1{x ≥ τ₁}`. Counterexample `spline_two_knot_printed_false` (`β = (0,0,1,0)`,
   `τ₁ = 0`, `τ₂ = 1`); corrected form continuous: `spline_two_knot_continuous`.

2. **§20.4, p. 711: the explicit Hermite formula** is printed
   `p_j(x) = j! Σ_{ℓ ≤ ⌊j/2⌋} (−1/2)^ℓ x^{ℓ−2j}/(ℓ!(j − 2ℓ)!)`. The exponent must be `j − 2ℓ`.
   Corrected: `orth_hermite_formula`; counterexample `orth_hermite_formula_printed_false`
   (`j = 2`, `x = 2`: the printed expression is `−1/16`, `p₂(2) = 3`).

3. **§20.10, p. 719: "By Theorem 20.2 the rate in Assumption 20.1.2 holds for polynomials if
   K² log(K)/n → 0 ..."** The rates `ζ_K = O(K)` (polynomials) and `O(K^{1/2})` (splines) are
   Theorem 20.3, not Theorem 20.2. Citation slip; no formal consequence (`theorem_20_3_poly`).

4. **§20.15, p. 724: "For linear splines a sufficient condition is for K to diverge faster than
   K^{1/4}".** Should be `n^{1/4}`: linear splines give `δ*_K = O(K^{−2})`
   (`theorem_20_1_linear_spline`), so `nδ*_K² → 0` needs `n K^{−4} → 0`.

5. **§20.24, p. 730: the tensor-product polynomial** is printed with sums `j₁, …, j_d = 1, …, p`
   and `K = 1 + p^d`, said to include "all powers and cross-products". With sums starting at 1 the
   pure powers of a single regressor (e.g. `x₁` for `d = 2`, `p = 1`) and lower-order
   interactions are missing; the full tensor basis has sums from 0 and `K = (p + 1)^d`. Recorded
   only (a counting statement about the description of a basis).

6. **(20.36), p. 731: the reduced-form coefficient matrix** has bottom row `Γ₁₃ Γ₁₃ Γ₂₃`; it should
   be `Γ₁₃ Γ₂₃ Γ₃₃`. Notation slip. The claims built on it are proved: the matrix is lower
   triangular with unit diagonal and nonsingular for every `K = L` (`npiv_gamma_lowerTriangular`,
   `npiv_gamma_det`, `npiv_moment_expand`) and equals `[[1,0,0],[0,1,0],[3σ²,0,1]]` for `K = 3`
   (`npiv_gamma_three`).

7. **§20.27, p. 733: the NPIV non-identification example `δ(x) = sin(x/π)`.** `sin(x/π)` has
   period `2π²`, and `∫₀² sin(x/π) dx = π(1 − cos(2/π)) > 0` (`z = 1`), so (20.38) fails
   (`npiv_sin_div_pi_printed_false`). The intended function is `sin(πx)` (period 2), which
   integrates to zero over every interval of length 2 (`npiv_sin_pi_null`), and then completeness
   fails (`npiv_not_complete`); footnote 10's general statement is `npiv_periodic_null`.

8. **Exercise 20.4, p. 743: the "quadratic spline"** contains `β₂x³`; it must be `β₂x²`. The
   printed function is not piecewise quadratic (`exercise_20_4_printed_false`); the exercise is
   solved for the corrected basis (`exercise_20_4`).

9. **Proof of Theorem 20.10, (20.57), p. 742: `|r_K(x)| ≤ (1 + ζ_K(x))δ*_K ≤ 2ζ_K(x)δ*_K`.** The
   second inequality needs `ζ_K(x) ≥ 1`, which holds when the basis contains the constant
   (`regb_one_le_zeta`; true for polynomials and splines) but not in general. `eq_20_57` proves
   both forms, the second under `1 ≤ ζ_K(x)`; `theorem_20_10` assumes a constant regressor.

10. **Survey item checked and found correct: (20.24)** is printed `O_p(δ_K² + K/n)` on the page
    image (the extracted text had dropped the square); `theorem_20_7` proves it as printed.

## Departures

11. **Theorem 20.1 (Jackson).** The book cites Lorentz (1986) and Schumaker (2007); it is proved:
    polynomials `theorem_20_1_poly` (from Miao's `ni_jackson_lipschitz` in DynamicProgramming
    `NumericalMethods`, an affine rescaling, the derivative step `jackson_deriv_step` and
    Weierstrass for `m^{(α)}`), splines `theorem_20_1_spline` (B-spline quasi-interpolant and the
    same derivative step), linear splines `theorem_20_1_linear_spline` (`O(K^{−2})`). The
    hypothesis "`m^{(α)}` uniformly continuous on a compact `S`" is `ContDiffOn ℝ α m [a, b]` on a
    compact interval; spline rates are indexed by the number `N` of uniform knots (`K = N + s + 1`).
    (20.7) is stated on a compact interval (`eq_20_7`).

12. **Theorem 20.3.** Part 1 (polynomials) is proved with the explicit constant
    `ζ_K ≤ K/√(c(b − a))` when the density is at least `c` on `[a, b]` (`theorem_20_3_poly`), via a
    Nikolskii inequality from Legendre polynomials (`regb_nikolskii_Icc`). Part 2 (splines,
    `O(K^{1/2})`, Newey 1997) is **not formalised** (needs the local stability of B-spline bases).
    The exact value `ζ_K = K` is proved for `X ∼ U[−1, 1]` (`regb_zetaSup_powerBasis_uniform`);
    the book states it for `U[0, 1]`, an affine reparametrisation of the same polynomial space.

13. **Theorem 20.4** is proved under `ζ_K²K/n → 0`, the condition the book's own proof (§20.31)
    uses (`theorem_20_4`). The sharp version under Assumption 20.1.2 (`ζ_K² log K/n → 0`, Belloni et
    al. 2015, Lemma 6.2) needs a matrix Bernstein/Rudelson inequality, not available; it is not
    formalised. Theorems 20.5–20.10 take its conclusion `‖Q̃_K − I‖ →p 0` (with `ζ_K²/n → 0`) as a
    hypothesis, and `_of_rate` corollaries discharge it under `ζ_K²K/n → 0`
    (`asy_theorem_20_5_of_rate`, `asy_theorem_20_6_of_rate`, `norm_theorem_20_8_of_rate`).

14. **Theorem 20.5, (20.21)** is stated as `λ_max(Q̃⁻¹) →p 1` and `1/λ_min(Q̃) →p 1` with the
    identity `λ_max(A⁻¹) = 1/λ_min(A)` for `A > 0` (`theorem_20_5_lambda`, `asy_lambdaMax_inv`);
    it needs `K ≥ 1` eventually. Assumption 20.1.1 is stated for `K ≥ 1` (`asy_Assumption201`).

15. **Error assumptions.** `E[e | X] = 0` is used in the forms `E[X_K e] = 0` (Theorems 20.6–20.7)
    or `E[g(X)e] = 0` for square-integrable `g(X)` (Theorems 20.8–20.10); `σ²(x) ≤ σ̄²` and
    Assumption 20.2.1–2 are stated in integrated form (`E[g(X)e²] ≤ σ̄²E[g(X)]` for measurable
    `g ≥ 0`, `norm_Assumption202`). The upper bound `E[e² | X] ≤ σ̄²` is derived from 20.2.1
    (`norm_sigmaBar`), as the book says on p. 741.

16. **Constants in (20.45), (20.48), (20.49).** `λ_max(Q̃⁻¹)²` is replaced by its bound
    `(1 − ‖Q̃ − I‖)⁻²` (`eq_20_45`); (20.48) is bounded by truncation on `‖Q̃ − I‖ ≤ η` and
    independence instead of `σ̄²‖I − Q̃‖‖Q̃⁻¹ − I‖`; `e_K² ≤ 2r_K² + 2e²`. Rates are unchanged.

17. **(20.25)** (`theorem_20_7_rate`) is proved for polynomials; the spline version needs a
    spline instance with `Q_K > 0`, not constructed. Theorem 20.2's spline parts are proved
    (`theorem_20_2_spline`, `theorem_20_2_linear_spline`).

18. **Theorem 20.8** is proved in the form `√n(a_K′β̂ − a_K′β_K)/V_K^{1/2} →d N(0, 1)`, with the
    book's form (20.26) `theorem_20_8_functional` (linear `a`, `θ − a(r_K) = a_K′β_K`); `a_K ≠ 0`
    is required eventually and Assumption 20.2.3 along `K_n → ∞`. Theorem 20.10 assumes in addition
    that `x` lies in the set carrying `X` on which `δ*_K` is computed and that `m` is bounded there.

19. **Exercise 20.8(a)** is proved as the identity `E[e_K | Z] = E[r_K(X) | Z]`; "not zero in
    general" is not given a probabilistic counterexample. (c) is shown by a moment-equation
    counterexample (`exercise_20_8_c`).

20. **Jackson kernel material** is not re-proved here: an earlier draft duplicated Miao's kernel
    lemmas; the module now depends on `ni_jackson_lipschitz` (Miao `NumericalMethods`, reached
    through the declared `HMFunctionApproximation` dependency).
