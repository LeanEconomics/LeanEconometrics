# Hayashi Chapter 7: Extremum Estimators, in Lean

This is the `Hayashi/ExtremumEstimators` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 7 of Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), pp. 445–506, cited
by the book's printed pages; every formula was read from the page images. Run the commands below
from this directory. [Return to the library index](../../README.md).

The general theory of the chapter (Lemma 7.1, Propositions 7.1–7.11, Lemma 7.2, the
Kullback–Leibler inequality, the information matrix equality, the constrained estimator and the
trinity, Tables 7.1–7.2, Analytical Exercises 1, 2 and 3(b), (e), (f)) is proved once in the
foundation project F6 (`Foundations/ExtremumEstimators`); this project proves the rest of the
chapter on top of it. It covers the worked examples: the normal mean (ML = GMM = sample mean),
the normal linear regression (ML = OLS, the concave reparameterisation of Example 7.7,
identification, dominance and consistency of conditional ML, the score, Hessian and information
matrix with the Gaussian third and fourth moments, and the Hessian limit (7.3.19)), and probit
(strict log-concavity of `Φ`, the bound (7.2.14), identification and consistency, the score,
Hessian and information matrix). It also proves NLS and the CES and Euler-equation examples,
the GMM information bound (7.3.37) and the nonlinear `J` test (both cited by Hayashi),
Newton–Raphson and Gauss–Newton with a local convergence theorem for Newton's method,
Analytical Exercise 3 and every Review Question with a provable claim that F6 does not cover. A
printed error after (7.3.25) (the term in braces is in `(−1, 0)`, not between 0 and 2) and a
printed answer to Review Question 7.3.3 (the answer is "yes" for the first estimator) are
corrected with Lean refutations; the [corrections](docs/corrections.md) list every departure,
and the [source map](docs/source-map.md) locates every item. The consistency theorems for
probit and normal regression have concrete instances (fair coins, Gaussian draws). The project
depends on F6, F4 and F1, Hayashi Chapters 1 and 3, and (through F6) on F3's Mills-ratio
results. The library contains **168 theorems**.

* **Second moments** (pp. 465–478): `E(xx')` nonsingular gives `P{x'h ≠ 0} > 0`
  (`ebas_measure_ne`), its weighted version (`ebas_weighted_det`) and the law of total
  expectations (`ebas_integral_mul_condExp`).
* **Probit** (Examples 7.3, 7.6, 7.9, 7.11): (7.1.14)–(7.1.15), (7.2.4)–(7.2.5), concavity
  (`example_7_6`), (7.2.14) and footnote 9, consistency (`example_7_9`), the score and Hessian
  (7.3.21)–(7.3.22), the braces in `(−1, 0)` (`example_7_11_braces`), (7.3.23)–(7.3.26).
* **Normal models** (Examples 7.1, 7.2, 7.7, 7.8, 7.10): (7.1.8), (7.1.13), ML = OLS
  (`example_7_2`), (7.2.7) and Example 7.7, identification and consistency (`example_7_8`),
  (7.3.17)–(7.3.19), Review Questions 7.3.2–7.3.3.
* **NLS and GMM** (§§7.1–7.2): (7.1.19), Example 7.4, (7.1.23), Example 7.5, Review Questions
  7.1.4–7.1.5 and 7.2.6–7.2.7.
* **Efficiency** (pp. 481–482): (7.3.37) (`eq_7_3_37`) and `J →d χ²(K − p)` (`eff_J`).
* **Numerical optimization** (§7.5): (7.5.1)–(7.5.12), Gauss–Newton = Newton–Raphson for linear
  moments, local quadratic convergence of Newton's method (`nopt_newton_converges`).
* **Analytical Exercise 3** and the **Review Questions** of §§7.1–7.5.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [`Basic`](HAYExtremumEstimators/Basic.lean) | 10 | `E(xx')` and identification, weighted second moments, pull-out (pp. 465–478) |
| [`Probit`](HAYExtremumEstimators/Probit.lean) | 17 | Examples 7.3, 7.6, 7.9: (7.1.14)–(7.1.15), (7.2.4)–(7.2.5), (7.2.14), fn 9, consistency |
| [`ProbitNormality`](HAYExtremumEstimators/ProbitNormality.lean) | 20 | Example 7.11: (7.3.20)–(7.3.26), printed error after (7.3.25) |
| [`NormalRegression`](HAYExtremumEstimators/NormalRegression.lean) | 18 | Examples 7.2, 7.7, 7.8: (7.1.12)–(7.1.13), (7.2.7), identification, consistency |
| [`RegressionNormality`](HAYExtremumEstimators/RegressionNormality.lean) | 24 | Example 7.10: (7.3.16)–(7.3.19), Gaussian moments, RQs 7.3.2–7.3.3 |
| [`NormalMean`](HAYExtremumEstimators/NormalMean.lean) | 5 | Example 7.1: (7.1.7)–(7.1.8), ML and GMM for the mean |
| [`NumericalOptimization`](HAYExtremumEstimators/NumericalOptimization.lean) | 20 | §7.5: (7.5.1)–(7.5.12), Newton convergence, RQs 7.5.1–7.5.2 |
| [`NLSGMM`](HAYExtremumEstimators/NLSGMM.lean) | 16 | (7.1.18)–(7.1.28), Examples 7.4–7.5, RQs 7.1.4–7.1.5, 7.2.6–7.2.7 |
| [`Efficiency`](HAYExtremumEstimators/Efficiency.lean) | 6 | (7.3.37) and the nonlinear `J` test (p. 481) |
| [`Exercises`](HAYExtremumEstimators/Exercises.lean) | 11 | Analytical Exercise 3 (a)–(f) (pp. 503–505) |
| [`ReviewQuestions`](HAYExtremumEstimators/ReviewQuestions.lean) | 21 | Review Questions of §§7.1–7.5 not in F6 |

## Build and verify

```bash
lake build
python3 scripts/verify.py > verification/log.txt 2>&1
tail -1 verification/log.txt
```

`verify.py` builds the library, elaborates all sources afresh with the standard linter set, and
audits every named declaration for axioms (only `propext`, `Classical.choice` and `Quot.sound`
are allowed).
