# Hansen Chapter 22: M-Estimators, in Lean

This is the `Hansen/MEstimators` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 22 of Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), cited by the
manuscript's printed pages (pp. 761–771). Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 22 treats m-estimators `θ̂ = argmin_Θ (1/n) Σ ρ(Yᵢ, Xᵢ, θ)`: examples, identification,
consistency under uniform convergence (Definition 22.1, Theorems 22.1–22.3), asymptotic
normality (Theorem 22.4), broader conditions (Theorems 22.5–22.6) and covariance matrix
estimation. Following the programme's decision 1, the general theorems are proved once in F6
(`Foundations/ExtremumEstimators`, in Hayashi's ergodic stationary setting) and restated here
under Hansen's names. New here are the examples (OLS with its sandwich, NLLS, LAD and the
quantile check function, ML identification, probit), identification and its relation to
Theorem 22.1's condition 2, a Lean version of Figure 22.1(a) (pointwise convergence without
consistency), the score algebra (22.1)–(22.2), the ML case `V = Q⁻¹`, the asymptotic
equicontinuity step of the proof of Theorem 22.4, the cluster and Newey–West estimators, the
conditional density of Exercise 22.1(a) and the information identity of Exercise 22.1(c). The
**probit marriage example** has two printed errors: with the printed intercept `+3.73` every
fitted probability exceeds `1 − 10⁻⁸`, and the probability decreases in age beyond `49.1`, so it
is not "increasing in age". Theorems 22.5–22.6 (empirical-process theory) are deferred (proposal
decision 6). Printed errors and departures are in [corrections](docs/corrections.md).
The library contains **76 theorems**.

* **Examples and identification** (§§22.1–22.3): `S = E Sₙ` (`eq_22_S`), the five examples
  (`example_*`, `checkFn`, `probitRho`), `IsIdentifiedBy`, and the marriage example
  (`marriage_printed_near_one`, `marriage_not_increasing`).
* **Consistency** (§§22.4–22.5): Definition 22.1 (`def_22_1`), Theorem 22.1 (`theorem_22_1`,
  `theorem_22_1_cond2_iff`, `wellSeparated_iff_seq`), Figure 22.1(a) (`fig_22_1a`), Theorems
  22.2–22.3 and their time-series versions, with an instance.
* **Asymptotic distribution** (§§22.6–22.7, 22.9): (22.1)–(22.3), Theorem 22.4
  (`theorem_22_4`), the ML case, footnote 3, and `rₙ = o_p(1)` (`theorem_22_4_rn`).
* **Covariance estimation** (§22.8): (22.5) (`eq_22_5`), `eq_22_5_ml_iff`, cluster and
  Newey–West `Ω̂`, standard errors.
* **Exercises** 22.1–22.4 (analytic parts).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| `HANMEstimators/Examples.lean` | 25 | §§22.1–22.3: examples, identification, the probit marriage example |
| `HANMEstimators/Consistency.lean` | 13 | §§22.4–22.5: Definition 22.1, Theorems 22.1–22.3, Figure 22.1(a) |
| `HANMEstimators/Normality.lean` | 14 | §§22.6–22.7, 22.9: (22.1)–(22.3), Theorem 22.4, the proof's equicontinuity step |
| `HANMEstimators/Covariance.lean` | 7 | §22.8: (22.5), ML variance, cluster and Newey–West estimators |
| `HANMEstimators/Exercises.lean` | 17 | Exercises 22.1–22.4 |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```
