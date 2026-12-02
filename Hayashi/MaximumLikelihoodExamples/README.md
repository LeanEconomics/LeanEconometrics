# Hayashi Chapter 8: Examples of Maximum Likelihood, in Lean

This is the `Hayashi/MaximumLikelihoodExamples` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 8 of Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), pp. 507–556, cited
by the book's printed pages; every formula was read from the page images. Run the commands below
from this directory. [Return to the library index](../../README.md).

The chapter applies the maximum likelihood theory of Chapter 7, which the foundation project F6
(`Foundations/ExtremumEstimators`) proves once (Propositions 7.5–7.9, the trinity); this project
proves the models on top of it and of F1 (matrix algebra), F3 (the truncated normal and the
inverse Mills ratio), F4 (the strong law), Hayashi Chapter 7 (probit and normal-regression
machinery, identification from nonsingular `E(xx')`, Example 7.2: ML = OLS) and Chapter 1. Logit
ML is shown consistent and asymptotically normal with `Avar = E[Λ(1 − Λ)xx']⁻¹`, assembled from
F6's Propositions 7.6 and 7.9 with a concrete instance. The new results include a law of total
expectations for binary conditional densities, the uniqueness of the maximiser of
`log|A| − tr(AB)` and the strict form of `|A + B| ≥ |A|`, the Tobit mixed density, and the
stationary law of the Gaussian AR(1). Two printed slips are recorded (footnote 3's "more than two
local maxima", and a reference to a nonexistent Review Question 2 in §8.4); the
[corrections](docs/corrections.md) list every departure and the
[source map](docs/source-map.md) locates every item. The library contains **183 theorems**
(declarations).

* **Logit** (§8.1): `Λ = Real.sigmoid`, the likelihood (8.1.1)–(8.1.5), `Λ' = Λ(1 − Λ)`, the score
  and Hessian as Fréchet derivatives, concavity, identification (8.1.10), the bound (8.1.11),
  consistency for ergodic stationary data, the conditional and unconditional information matrix
  equality (8.1.12), footnote 2, asymptotic normality and (8.1.13), with instances.
* **Truncated regression** (§8.2): (8.2.2)–(8.2.5) from F3, conditional moments, selection on `x`
  (8.2.8), the post-truncation density and likelihood (8.2.9)–(8.2.14), score and Hessian
  (8.2.15)–(8.2.16), the Hessian is not negative semidefinite, identification, `E[s | x] = 0`,
  the Jacobian (8.2.18), Review Questions 8.2.1–8.2.2.
* **Tobit** (§8.3): `y = max{y*, c}`, the mixed density (8.3.6), the likelihood (8.3.8)–(8.3.10),
  Olsen's concavity, score and Hessian (8.3.11)–(8.3.12), `E(y | x)` and negative
  semidefiniteness (Review Questions 8.3.1–8.3.2).
* **Multivariate regression** (§8.4): the Gaussian likelihood in trace form (8.4.6)–(8.4.11),
  the unique maximiser of `log|A| − tr(AB)`, the concentrated likelihood (8.4.13), and
  ML = OLS with a unique maximiser.
* **FIML** (§8.5): structural and reduced forms, the likelihood (8.5.15)–(8.5.20), concentration
  (8.5.21)–(8.5.23), the LR test of overidentifying restrictions and its degrees of freedom,
  invariance, and ML estimation of SUR (score, `δ̂(Σ)`, iterated SUR fixed points).
* **LIML** (§8.6): the augmented complete system with `|Γ̄| = 1`, the LIML objective, the
  `k`-class (OLS `k = 0`, 2SLS `k = 1`), `W̃ − W ≥ 0`, `k ≥ 1`, and `k = 1` (`LR = 0`) in the
  just-identified case.
* **Serial correlation** (§8.7): the QML sandwich (8.7.3), the prediction-error decomposition,
  the stationary law and exact likelihood of the Gaussian AR(1), conditional ML = OLS for AR(1),
  AR(p) and VAR(p), and the score as a martingale difference sequence.
* **Exercises**: Analytical Exercises 1–4 (generalised variance, `Ω̂(Π)` positive definite almost
  surely for large `n`, FIML identification ⇔ rank condition, excluded instruments).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [`Logit`](HAYMaximumLikelihoodExamples/Logit.lean) | 51 | §8.1, pp. 507–511 |
| [`Truncated`](HAYMaximumLikelihoodExamples/Truncated.lean) | 26 | §8.2, pp. 511–518 |
| [`Tobit`](HAYMaximumLikelihoodExamples/Tobit.lean) | 13 | §8.3, pp. 518–521 |
| [`MultivariateRegression`](HAYMaximumLikelihoodExamples/MultivariateRegression.lean) | 19 | §8.4, pp. 521–526 |
| [`FIML`](HAYMaximumLikelihoodExamples/FIML.lean) | 22 | §8.5, pp. 526–537 |
| [`LIML`](HAYMaximumLikelihoodExamples/LIML.lean) | 9 | §8.6, pp. 538–543 |
| [`SerialML`](HAYMaximumLikelihoodExamples/SerialML.lean) | 11 | §8.7, pp. 543–551 |
| [`Exercises`](HAYMaximumLikelihoodExamples/Exercises.lean) | 16 | Analytical Exercises 1–4 (pp. 551–555) |
| [`ReviewQuestions`](HAYMaximumLikelihoodExamples/ReviewQuestions.lean) | 16 | Review Questions of §§8.1–8.7 |

## Build and verify

```bash
lake build
python3 scripts/verify.py > verification/log.txt 2>&1
tail -1 verification/log.txt
```

`verify.py` builds the library, elaborates all sources afresh with the standard linter set, and
audits every named declaration for axioms (only `propext`, `Classical.choice` and `Quot.sound`
are allowed).
