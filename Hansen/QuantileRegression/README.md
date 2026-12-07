# Hansen Chapter 24: Quantile Regression, in Lean

This is the `Hansen/QuantileRegression` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 24 of Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), cited by the
manuscript's printed pages (pp. 789–810). Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 24 treats median and quantile regression: the median and quantiles as minimisers of the
absolute and check losses (Theorems 24.1–24.2), conditional quantiles, equivariance, quantile
shapes, LAD and quantile regression as convex, piecewise-linear m-estimators, consistency and
asymptotic normality (Theorems 24.3–24.4), covariance estimation and clustering, quantile causal
effects (Theorem 24.5) and the random-coefficient representation. Following decision 1, the check
function and Theorem 22.3 come from Chapter 22 (`Hansen.MEstimators`), the quantile function and
the probability integral transform from F3, the convexity lemma and the convexity route to
consistency from F6, the random sample, LLN, CLT and Slutsky lemmas from F4, and the kernel
density estimator from Chapter 19. Conditional quantiles are generalised inverses of Mathlib's
regular conditional distribution `condDistrib`. Theorem 24.4 is proved by the convexity route
(Knight's identity, the convexity lemma and the Hjort–Pollard argmin lemma) in place of Hansen's
stochastic-equicontinuity route (Theorem 22.6, deferred by proposal decision 6). Printed errors
are corrected with Lean counterexamples or proofs: `Ω̂_τ` with `1/h` instead of `1/n` (p. 800),
the derivative sign in the proofs of Theorems 24.1–24.2 (p. 808), uniqueness of the minimiser
without strict monotonicity of `F` (a flat-cdf counterexample), "bounded below" for "bounded
above" (p. 809), the tilt condition `τ > 0` for `τ > 0.5` (p. 794), "parabolic" quantile
functions (p. 797), and equivariance for nondecreasing but not left-continuous transformations
(p. 794); the proof of Theorem 24.5 uses Assumption 24.1.4 explicitly. CLAD and censored
quantile regression distribution theory are deferred (proposal decision 6). Printed errors and
departures are in [corrections](docs/corrections.md); every item is mapped in the
[source map](docs/source-map.md). The library contains **194 theorems**.

* **Check function and sample criteria** (§§24.2–24.4, 24.6): `sgnH`, `psiTau`, (24.10)
  (`eq_24_10`), subgradient inequalities, the tilt (`check_tilt_iff`), `qrCrit`/`ladCrit`
  convex, continuous, affine on facets, the linear-programming form, non-unique minimisers and
  the exact first-order condition (24.17) (`eq_24_17`).
* **Theorems 24.1–24.2** (§§24.2, 24.4): the minimisers of `E ρ_τ(Y − θ)` are exactly the
  `τ`-quantiles (`pop_isMinOn_iff`), (24.2), (24.3), (24.11), (24.12)
  (`theorem_24_1_eq_24_2`, …, `theorem_24_2_eq_24_12`), the corrected derivative
  (`pop_hasDerivAt`) and uniqueness (`theorem_24_2_unique`), with the printed-error
  counterexamples.
* **Equivariance and shapes** (§§24.4–24.5): `quantile_map_eq` (left-continuous `φ`),
  `equivariance_printed_false`, parallel and random-coefficient quantiles, the hyperbola.
* **Conditional quantiles** (§§24.2, 24.4): `condQuantile`, (24.4), (24.5), (24.13), (24.14) via
  `condExp` and `condDistrib`, the linear models (24.6), (24.15), and the first-order condition
  (24.8)/(24.16) (`eq_24_16_foc`).
* **Causal effects and random coefficients** (§§24.11–24.12): `theorem_24_5_qreg`,
  `theorem_24_5_qte`, `theorem_24_5_ae`, `exercise_24_12`, `random_coef_repr`.
* **Covariance matrices** (§§24.7–24.9): `Ω_τ = τ(1 − τ)Q` (`exercise_24_11`), (24.19), the
  three covariance levels, the estimators (the corrected `Ω̂_τ`, the uniform-kernel `Q̂_τ` as
  Chapter 19's kernel density estimator), clustering.
* **Identification and Theorem 24.3** (§§24.7, 24.16): `beta_tau_unique` (Knight's remainder and
  the first-order condition), `theorem_24_3` (compact, Theorem 22.3), `theorem_24_3_convex`
  (convexity lemma, no compactness), `eq_24_22_bound`.
* **Theorem 24.4** (§§24.7, 24.16): `knightSum_tendsto`, `argmin_close`, `wn_clt`,
  `theorem_24_4_bahadur`, `theorem_24_4`.
* **Non-vacuity** (`Instances`): `Yᵢ ~ U[0, 1]`, `Xᵢ = 1`, `τ = 1/2` satisfies every hypothesis
  of the identification lemma and Theorems 24.3–24.4 (`beta_tau_unique_instance`,
  `theorem_24_3_instance`, `theorem_24_4_instance`).
* **Exercises** (pp. 809–810): Exercises 24.1–24.12 (analytic parts).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| `CheckFunction` | 27 | `sgn`, `ψ_τ`, (24.10), subgradients, tilt, sample criteria, LP form, (24.17) |
| `Population` | 36 | Theorems 24.1–24.2, minimiser characterisation, derivative, uniqueness, counterexamples |
| `Equivariance` | 12 | equivariance (corrected), monotonicity in `τ`, quantile shapes |
| `Conditional` | 20 | conditional quantiles, (24.4)–(24.6), (24.13)–(24.16), (24.8) |
| `Causal` | 9 | Theorem 24.5, Exercise 24.12, the random-coefficient representation |
| `Covariance` | 19 | `Ω_τ`, `Q_τ`, `V_τ`, (24.19), estimators, clustering |
| `Identification` | 11 | Knight's remainder, identification of `β_τ`, the bound on (24.22) |
| `Consistency` | 7 | Theorem 24.3 (compact and convexity routes) |
| `NormalityLemmas` | 8 | coercivity, the argmin lemma, the second-order expansion |
| `Normality` | 16 | Theorem 24.4 by the convexity route, Bahadur representation |
| `Instances` | 20 | non-vacuity: the uniform median model satisfies Theorems 24.3–24.4 |
| `Exercises` | 9 | Exercises 24.3–24.5, 24.8–24.9 |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```

`verify.py` builds the library, elaborates all sources freshly and audits every declaration's
axioms (only `propext`, `Classical.choice` and `Quot.sound` are allowed).
