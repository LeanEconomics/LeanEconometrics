# Hansen Chapter 19: Nonparametric Regression, in Lean

This is the `Hansen/NonparametricRegression` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 19 of Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), pp. 671–706,
cited by the manuscript's printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

The project formalises kernel regression. The five kernels of Table 19.1 are shown to be
normalized second-order kernels with the printed roughness constants; the Nadaraya–Watson,
local linear and local polynomial estimators are weighted least squares; the AIMSE-optimal
bandwidth (Theorem 19.3, and Theorem 19.11 for `d` regressors) is the unique minimiser, with the
constant `1.65`; and the Epanechnikov kernel minimises the roughness among normalized kernels
(Theorem 19.4, proved directly rather than by the calculus of variations).

The asymptotic theory of the Nadaraya–Watson estimator is proved from an i.i.d. sample: kernel
density consistency, consistency (Theorem 19.8), the conditional variance (Theorem 19.2.1),
asymptotic normality with bias (Theorem 19.9) and under undersmoothing (Theorem 19.10), the last
two through Foundations F4's Lindeberg–Feller theorem. The kernels have bounded support, the
book's own assumption for its proofs; with it, continuity of `m`, `f`, `σ²` at `x` suffices,
which closes a gap in the printed proofs (continuity only near `x`, limits over the whole line).

Every hypothesis bundle has a proved instance. The [corrections](docs/corrections.md) record the
printed errors and the departures; the [source map](docs/source-map.md) locates every item,
including the local linear asymptotics and Theorems 19.1.1 (in its `o_p` form), 19.5 and 19.6,
which are not formalised. Cross-validation is unbiased for the IMSE (Theorem 19.7).

The project depends on F4 (`EMFAsymptotics`) and DynamicProgramming `ApproximationAndLearning`.
The library contains **146 theorems**.

* **Kernels** (§19.3, Definitions 19.1–19.2, Table 19.1): `IsKernel`, `IsNormalizedKernel`,
  odd moments, rescaling, and the five kernels with their `R_K`.
* **Epanechnikov** (Theorem 19.4): `epan_roughness_le`, the scale-free form, and the efficiency
  losses of p. 681.
* **AIMSE** (§§19.8–19.9, 19.23): Theorems 19.3, 19.4, 19.11, (19.7), the constant `1.65`,
  footnote 3.
* **Estimators** (§§19.2–19.5): binned means, NW, local linear/polynomial as weighted least
  squares (via DynamicProgramming's `least_squares`), exactness on polynomials, bandwidth limits.
* **Finite-sample moments** (§§19.6–19.7, 19.11–19.16): (19.3), (19.4), the sandwich covariance,
  (19.18), leave-one-out errors, the CV criterion, and Theorem 19.7 (`E[CV] = σ² + IMSE`).
* **Kernel averages and consistency** (§19.26): a triangular-array WLLN, the approximate
  identity, PSE Theorem 17.6, Theorems 19.8 and 19.2.1.
* **Bias and normality** (§19.26): Peano remainders, the bias expansion (19.32), the Lindeberg
  step, Theorems 19.9 and 19.10.
* **Exercises** 19.1–19.6.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| `Kernels` | 24 | Definitions 19.1–19.2, kernel moments, roughness, rescaling |
| `KernelTable` | 21 | Table 19.1: five kernels, normalization, `R_K` |
| `Epanechnikov` | 12 | Theorem 19.4 (roughness), efficiency losses |
| `AIMSE` | 17 | (19.5)–(19.7), Theorems 19.3, 19.4, 19.11, `1.65`, footnote 3 |
| `Estimators` | 11 | (19.1), (19.2), NW/LL/LP as weighted least squares |
| `FiniteSample` | 14 | (19.3), (19.4), sandwich, (19.17)–(19.19), leave-one-out, CV |
| `CrossValidation` | 2 | Theorem 19.7 |
| `Exercises` | 8 | Exercises 19.1–19.6 |
| `KernelAverages` | 10 | WLLN for arrays, approximate identity, PSE Theorem 17.6 |
| `Model` | 7 | `NPModel`, `IsBSKernel`, `IsBandwidth`, (19.14), instances |
| `Consistency` | 7 | Theorem 19.8, Theorem 19.2.1 |
| `BiasExpansion` | 5 | (19.30)–(19.32) |
| `Normality` | 8 | Theorems 19.9 and 19.10 |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```

The verifier builds the library, elaborates all sources afresh and audits every declaration for
axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
