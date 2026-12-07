# Hansen Chapter 21: Regression Discontinuity, in Lean

This is the `Hansen/RegressionDiscontinuity` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 21 of Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), pp. 746–759,
cited by the manuscript's printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

The project formalises the regression discontinuity design. Identification is proved in a
framework where the conditional law of the potential outcomes given the running variable is a
family of measures, so that `m(c+)` and `m(c−)` are one-sided limits of genuine functions; these
functions are shown to be versions of the conditional expectations. Theorem 21.1 (sharp RD) is
proved as stated; Theorem 21.2 (fuzzy RD) is proved with the hypotheses its proof uses, that the
one-sided limits of the treatment probability exist and differ and that treatment and treatment
effect are independent conditionally on `X`, and the printed version is refuted.

The estimators are the one-sided local linear fits of Hansen Ch 19 (weighted least squares).
The project proves (21.2), exactness and conditional unbiasedness for linear CEFs, the exact
conditional variance `[V₀]₁₁ + [V₁]₁₁` and its estimator (correcting the printed
`[V̂₀]₁₁ + [V̂₀]₁₁`), that the window regression (21.4) is local linear regression with the
rectangular kernel (Exercise 21.4) with matching robust standard errors, the kernel and
bandwidth conversions, the rule-of-thumb constants, and for the fuzzy design the ratio
estimator, its linearisation, its asymptotic distribution by Slutsky's theorem and the
delta-method variance (the printed standard error is valid only at `θ = 0`). The asymptotic
bias and variance of the boundary local linear estimator are not formalised, because Hansen
Ch 19 leaves the local linear asymptotics open (see the [source map](docs/source-map.md)).

The library has no hypothesis structures; the identification theorems and the design
conditions have proved instances. The [corrections](docs/corrections.md) record nine printed
errors and the departures. The project depends on Hansen Ch 19
(`HANNonparametricRegression`), Ch 12 (`HANInstrumentalVariables`), Ch 2
(`HANConditionalExpectation`) and F4 (`EMFAsymptotics`). The library contains **86 theorems**.

* **Sharp RD** (§§21.2–21.3, 21.7): (21.1), Theorem 21.1 with a Gaussian instance, the CEF as
  a conditional expectation, covariates.
* **Fuzzy RD** (§21.10): `m = m₀ + θp`, Theorem 21.2 corrected, its counterexample and instance.
* **Estimation** (§§21.4–21.5): one-sided local linear fits, (21.2), exactness, unbiasedness,
  conditional variance, the variance estimator, kernel rescaling.
* **Simple estimator** (§21.8): the window regression (21.4) and its standard errors.
* **FRD estimation** (§21.11): (21.7), the sharp special case, the Wald/IV form, Slutsky
  asymptotics, the delta-method variance.
* **Bandwidth** (§§21.5–21.6, 21.8): bias with common bandwidths, (21.3), the reference second
  derivative, the unnormalized-kernel constants and bandwidth conversions.
* **Exercises** 21.1–21.3 (21.4 is in the simple estimator module; 21.5–21.9 are empirical).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| `Sharp` | 18 | (21.1), Theorem 21.1, instance, CEF as `condExp`, covariates (§21.7) |
| `Fuzzy` | 10 | `m = m₀ + θp`, Theorem 21.2 (corrected), counterexample, instance |
| `Estimation` | 25 | one-sided LL, (21.2), exactness, conditional mean and variance, `V̂`, rescaling |
| `SimpleEstimator` | 5 | (21.4) = rectangular LL (Exercise 21.4), robust standard errors |
| `FuzzyEstimation` | 9 | (21.7), sharp case, Wald = IV, Slutsky asymptotics, delta-method variance |
| `Bandwidth` | 15 | bias, (21.3), `m̂''`, constants 1.02/1.43, bandwidth conversions |
| `Exercises` | 4 | Exercises 21.1–21.3 |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```

The verifier builds the library, elaborates all sources afresh and audits every declaration for
axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
