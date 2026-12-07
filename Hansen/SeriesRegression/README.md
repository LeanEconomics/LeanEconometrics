# Hansen Chapter 20: Series Regression, in Lean

This is the `Hansen/SeriesRegression` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 20 of Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), pp. 707–745,
cited by the manuscript's printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

The project formalises series (sieve) regression. The polynomial, Legendre, Laguerre and
Hermite bases and the truncated-power spline basis are set up with their book formulas,
recurrences, orthogonality and smoothness; series least squares is invariant to
reparametrisation and is an equivalent-kernel estimator. Theorem 20.1, which the book cites to
Lorentz and Schumaker, is proved: Jackson's rate `δ*_K = o(K^{−α})` for polynomials and for
splines of order `s ≥ α`, and `O(K^{−2})` for linear splines; with it Theorem 20.2
(`δ_K ≤ δ*_K`). The normalized regressor length `ζ_K` satisfies `ζ_K = O(K)` for polynomials
(Theorem 20.3.1) and `ζ_K = K` for the uniform design.

The asymptotic theory is proved for an i.i.d. sample with growing `K = K_n`: the standardized
design converges (Theorems 20.4–20.5, under the condition `ζ_K²K/n → 0` of the book's proof),
the integrated squared error is `o_p(1)` and `O_p(δ_K² + K/n)` (Theorems 20.6–20.7, (20.25) and
the optimal `K ∼ n^{1/5}`), and linear functionals are asymptotically normal through Foundations
F4's Lindeberg–Feller theorem (Theorems 20.8–20.10). NPIV identification is completeness
(Proposition 20.1), with the corrected non-identification example `sin(πx)`.

Every hypothesis bundle has a proved instance (uniform regressors and errors, power basis,
`K = ⌊n^{1/4}⌋`). The [corrections](docs/corrections.md) record nine printed errors and the
departures; the [source map](docs/source-map.md) locates every item, including those not
formalised (Theorem 20.3.2 for splines, the sharp form of Theorem 20.4).

The project depends on F1, F2, F4, Hansen Ch 3 and, through them, Hansen Ch 2 and Hayashi Ch 1,
and on DynamicProgramming (Miao's `NumericalMethods`, reached through `HMFunctionApproximation`).
The library contains **316 theorems**.

* **Bases** (§§20.1–20.2, 20.4–20.5): `seriesFn`, `powerBasis`, `splineBasis`, `deltaStar`;
  Legendre, Laguerre, Hermite polynomials; spline slopes, derivatives and `C^{p−1}` smoothness.
* **Approximation** (§20.8): (20.7), Theorem 20.1 for polynomials (Jackson), splines and linear
  splines, (20.14), Theorem 20.2.
* **Regressor bounds** (§20.9): (20.15)–(20.17), invariance, `E ζ² = K`, Theorem 20.3.1,
  `ζ_K = K` for the uniform design.
* **Least squares algebra** (§§20.4, 20.7, 20.16–20.18): reparametrisation invariance, the
  equivalent kernel, (20.29), (20.30), the homoskedastic variance.
* **Asymptotics** (§§20.10–20.15, 20.31): Theorems 20.4–20.10, Assumptions 20.1–20.2 with
  instances, the optimal `K` and Figure 20.5.
* **NPIV** (§§20.26–20.29): (20.36), Proposition 20.1, the `sin(πx)` example, (20.39) rates.
* **Exercises** 20.1–20.8.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| `Basics` | 6 | (20.4), power basis, `δ*_K` (20.10), spline basis, uniform knots |
| `Jackson` | 15 | modulus of continuity, derivative step, Theorem 20.1 (polynomials) |
| `Approximation` | 2 | (20.7) Stone–Weierstrass |
| `SplineApprox` | 38 | B-splines, Theorem 20.1 (splines, linear splines), truncated powers |
| `Splines` | 13 | §20.5: linear and quadratic splines, misprint, `C^{p−1}` |
| `OrthogonalPolynomials` | 56 | §20.4: Legendre, Laguerre, Hermite (Hermite misprint) |
| `RegressorBounds` | 31 | (20.15)–(20.17), Theorem 20.3.1, `ζ_K = K` |
| `SeriesLeastSquares` | 8 | (20.5)–(20.6), reparametrisation, equivalent kernel, (20.29)–(20.30) |
| `MatrixConvergence` | 31 | (20.18), Assumption 20.1, Theorems 20.4–20.5 |
| `Consistency` | 35 | (20.43)–(20.46), (20.14), Theorems 20.2, 20.6, 20.7, optimal `K` |
| `Normality` | 47 | Assumption 20.2, Theorems 20.8–20.10, (20.52), (20.56)–(20.57) |
| `NPIV` | 14 | (20.36), Proposition 20.1, `sin(πx)`, (20.39), (20.41) |
| `Exercises` | 20 | Exercises 20.1–20.8 |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```

The verifier builds the library, elaborates all sources afresh and audits every declaration for
axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
