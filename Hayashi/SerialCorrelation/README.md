# Hayashi Chapter 6: Serial Correlation, in Lean

This is the `Hayashi/SerialCorrelation` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 6 of Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), pp. 365–444, cited
by the book's printed pages; every formula was read from the page images. Run the commands below
from this directory. [Return to the library index](../../README.md).

Most of the theory of linear processes, sample means and long-run variance estimation in
§§6.1–6.3, 6.5 and 6.6 (Propositions 6.1–6.5 and 6.8–6.10, Gordin’s CLT, the kernel and
VARHAC estimators) is proved once in the foundation project `Foundations/ErgodicStationary`
(F5); the [source map](docs/source-map.md) points to it item by item. This project proves the
rest: Proposition 6.7 (OLS for a stationary AR(p) with i.i.d. errors satisfies all the
assumptions of Chapter 2's Proposition 2.5, including the Brockwell–Davis nonsingularity of the
autocovariance matrix, which the book cites and which is proved here), the sequential `t` and
information-criterion lag selection rules, VARs as multivariate regressions, Chapter 3's GMM
results under Assumption 3.5′, estimation under conditional homoskedasticity and the failure of
GLS, the Prais–Winsten transformation, the forecast-error algebra of the forward-exchange-rate
application, multivariate filters, the absence of stationary unit-root AR(1) solutions, and the
remaining analytical exercises and review questions, together with the §6.2 material F5 left
open: the forward solution for `|φ| > 1`, common-root cancellation and the AR(∞)
representation, and the autocovariance-generating function with Proposition 6.6 (which the book
cites to Fuller). A model with MA(1) errors shows that Assumptions 3.1–3.4 and 3.5′ hold together
with `Γ₁ ≠ 0`. Proposition 6.7's hypotheses have a proved
instance (a Gaussian AR(1)). Two printed errors are corrected with Lean counterexamples (the
square root `C'C = V` on p. 417 and the sign of the companion polynomial in Analytical Exercise
7); the [corrections](docs/corrections.md) list every departure. The project depends on F5,
Chapter 2 (`HAYLargeSampleTheory`), Chapter 3 (`HAYSingleEquationGMM`) and Chapter 4
(`HAYMultipleEquationGMM`). The library contains **184 theorems**.

* **Autocovariance matrices** (§6.4, fn 6): Brockwell–Davis Proposition 5.1.1 in an inner
  product space and for covariance-stationary processes (`toep_linearIndependent`,
  `toep_posDef_autocov`).
* **Estimating autoregressions** (§6.4): the AR(p) regression, Assumptions 2.1–2.5 and 2.7,
  (6.4.2)–(6.4.4), **Proposition 6.7** (`prop_6_7`) and the Gaussian AR(1) instance
  (`arest_gaussian_ar1`).
* **Lag length and VARs** (§6.4): (6.4.6) for the sequential `t` rule, claim (1)
  `p̂_BIC ≤ p̂_AIC` for univariate and VAR criteria, (6.4.9)–(6.4.10).
* **GMM with serial correlation** (§6.6): Chapter 3's asymptotic normality and the `t`, Wald,
  `J` and `C` tests with `S = ΣΓ_j` (`prop_6_6_normal`, `prop_6_6_t`, `prop_6_6_wald`,
  `prop_6_6_J`, `prop_6_6_C`); `S` is positive semidefinite; an MA(1)-error instance
  (`gmminst_assumptions`).
* **ARMA algebra and spectra** (§6.2): `|φ| > 1` (`eq_6_2_4`), (6.2.12)–(6.2.13), the
  autocovariance-generating function, Proposition 6.6 (`prop_6_6`), (6.2.18)–(6.2.22) and
  Review Questions 6.2.6–6.2.7.
* **Conditional homoskedasticity** (§6.7): (6.7.3)–(6.7.12), the GLS inconsistency example, the
  Prais–Winsten matrix with `C'C = V⁻¹` (`eq_6_7_13`).
* **Forward exchange rates** (§6.8): (6.8.4)–(6.8.7), (6.8.10), Gordin's conditions for the
  forecast error.
* **Multivariate filters and unit roots** (§§6.2–6.3): (6.3.5)–(6.3.8′), Review Questions
  6.3.2–6.3.5, no covariance-stationary solution when `|φ| = 1`.
* **Analytical exercises** 4–8 and the review questions not covered by F5.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [`Toeplitz`](HAYSerialCorrelation/Toeplitz.lean) | 7 | Brockwell–Davis 5.1.1: nonsingular autocovariance matrices (p. 394, fn 6) |
| [`EstimatingAR`](HAYSerialCorrelation/EstimatingAR.lean) | 38 | AR(p) regression, Assumptions 2.1–2.5, 2.7, (6.4.1)–(6.4.4), Proposition 6.7, instance (pp. 392–394) |
| [`LagSelection`](HAYSerialCorrelation/LagSelection.lean) | 12 | Sequential `t` rule (6.4.6), (6.4.7), claim (1), VARs (6.4.9)–(6.4.12) (pp. 394–398) |
| [`PraisWinsten`](HAYSerialCorrelation/PraisWinsten.lean) | 7 | (6.7.13)–(6.7.14), `C'C = V⁻¹`, correction (p. 417) |
| [`HomoskedasticGMM`](HAYSerialCorrelation/HomoskedasticGMM.lean) | 10 | (6.7.3)–(6.7.12), GLS inconsistency (pp. 413–416) |
| [`GMMSerial`](HAYSerialCorrelation/GMMSerial.lean) | 5 | Assumption 3.5′: Chapter 3 carries over with `S = ΣΓ_j` (pp. 406–407) |
| [`GMMSerialTests`](HAYSerialCorrelation/GMMSerialTests.lean) | 4 | `t`, Wald and `C` statistics under Assumption 3.5′ (p. 407) |
| [`ForwardFX`](HAYSerialCorrelation/ForwardFX.lean) | 10 | (6.8.4)–(6.8.7), (6.8.10), Gordin's conditions (pp. 418–426) |
| [`GMMInstance`](HAYSerialCorrelation/GMMInstance.lean) | 7 | MA(1)-error GMM model satisfying Assumptions 3.1–3.4 and 3.5′ with `Γ₁ ≠ 0` |
| [`MatrixFilters`](HAYSerialCorrelation/MatrixFilters.lean) | 9 | (6.3.5)–(6.3.8′), Review Questions 6.3.2–6.3.5 (pp. 388–391) |
| [`UnitRoot`](HAYSerialCorrelation/UnitRoot.lean) | 6 | `|φ| = 1`: no covariance-stationary AR(1) (p. 378), Review Question 6.2.2 |
| [`Exercises`](HAYSerialCorrelation/Exercises.lean) | 16 | Analytical Exercises 4(a)(b), 5, 6, 7(a)–(c) with the sign correction, 8 (pp. 431–437) |
| [`ForwardAR1`](HAYSerialCorrelation/ForwardAR1.lean) | 7 | (6.2.3)–(6.2.4): `|φ| > 1`, forward solution; Review Question 6.2.1 (p. 377) |
| [`ARMAAlgebra`](HAYSerialCorrelation/ARMAAlgebra.lean) | 7 | (6.2.12) common roots, (6.2.13) AR(∞) under invertibility (pp. 382–383) |
| [`Spectrum`](HAYSerialCorrelation/Spectrum.lean) | 11 | (6.2.14)–(6.2.22), Proposition 6.6, Review Questions 6.2.6–6.2.7 (pp. 383–386) |
| [`ReviewQuestions`](HAYSerialCorrelation/ReviewQuestions.lean) | 12 | Review Questions 6.1.1, 6.1.4, 6.1.5, 6.2.1, 6.2.5, 6.4.1, 6.4.2, 6.5.1, 6.5.3 |
| [`ReviewQuestionsB`](HAYSerialCorrelation/ReviewQuestionsB.lean) | 16 | Review Questions 6.5.4–6.5.5, 6.6.1–6.6.2, 6.7.1–6.7.5, 6.8.1–6.8.2 |

## Build and verify

```bash
lake build
python3 scripts/verify.py
```

`scripts/verify.py` builds the library, elaborates the sources afresh, rejects `sorry`, `admit`,
new axioms and the other forbidden constructs, and audits the axioms of every declaration
(only `propext`, `Classical.choice` and `Quot.sound` are allowed). The log of the last run is in
[`verification/log.txt`](verification/log.txt).
