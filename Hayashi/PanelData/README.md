# Hayashi Chapter 5: Panel Data, in Lean

This is the `Hayashi/PanelData` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 5 of Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), pp. 323–364, cited
by the book's printed pages; every formula was read from the page images. Run the commands below
from this directory. [Return to the library index](../../README.md).

The project proves the large-sample theory of panel data for any finite number of periods and
regressors (finite index types). The error-components model is Chapter 4's multiple-equation
model with common coefficients and the SUR assumption, so the random-effects estimator inherits
Proposition 4.7. The fixed-effects estimator is studied directly, as least squares on the
within-transformed data: its algebra (the within transformation, LSDV), consistency, asymptotic
normality and the consistent estimation of its asymptotic variance with and without conditional
homoskedasticity (Propositions 5.1 and 5.3), unbalanced panels with the group-specific
annihilator (Proposition 5.4), the Hausman test (Proposition 5.2 and Appendix 5.A, including a
proof of Newey's rank lemma A.5), the GMM interpretation of fixed effects, the growth-convergence
application and the exact Nickell bias of fixed effects in the dynamic model. All seven
analytical exercises and every review question that makes a claim are proved; the
conditional-moment step of Analytical Exercise 1(c) rests on F3's conditional independence lemma
for random samples. The hypothesis bundles
(`ECModel`, `FEModel`, `UnbModel`, the arranged Hausman setting) have proved instances built
from i.i.d. Gaussian data. The [corrections](docs/corrections.md) list every departure and error
in the text (among them: `Avar(q̂)` in Proposition 5.2 need not be nonsingular — a proved
counterexample), and the [source map](docs/source-map.md) locates every item. The project
depends on F1 (`EMFMatrixAlgebra`), F3 (`EMFSamplingDistributions`), F4 (`EMFAsymptotics`) and
Hayashi Chapters 1, 3 and 4 (`HAYFiniteSampleOLS`, `HAYSingleEquationGMM`,
`HAYMultipleEquationGMM`), and through them Chapter 2, F5 and F6. The library contains
**290 theorems**.

* **The error-components model** (§5.1): the model, (5.1.1)–(5.1.15), random effects via
  Proposition 4.7, the within transformation.
* **Fixed effects** (§5.2): (5.2.1)–(5.2.24), Propositions 5.1–5.3, the Hausman test.
* **Unbalanced panels** (§5.3): (5.3.1)–(5.3.10), Proposition 5.4.
* **Convergence** (§5.4): (5.4.1)–(5.4.11).
* **Appendix 5.A**: the Hausman algebra, Newey's Lemma A.5, nonsingularity under the
  arrangement (5.A.12).
* **Analytical Exercises 1–7** and **Review Questions** for §§5.1–5.4; Exercise 1(c)'s
  conditional moments given the whole sample (`exercise_5_1_c_cond`, from F3's
  `cei_sample_errors_vec`).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [`Within`](HAYPanelData/Within.lean) | 25 | The within transformation (5.1.10)–(5.1.11), Anal. Ex. 2(a), (11), 2(i) (pp. 327, 352–355) |
| [`Asymptotics`](HAYPanelData/Asymptotics.lean) | 33 | Generic fixed-effects asymptotics: (5.2.4)–(5.2.9), (5.2.23)–(5.2.24) (pp. 330–336) |
| [`FixedEffects`](HAYPanelData/FixedEffects.lean) | 20 | (5.2.1)–(5.2.5), (5.2.15), p. 334, Anal. Ex. 1 (pp. 330–334, 350–352) |
| [`ErrorComponents`](HAYPanelData/ErrorComponents.lean) | 8 | The error-components model, (5.1.1)–(5.1.8), RQ 5.1.1, (5.1.6′) (pp. 324–329) |
| [`Identification`](HAYPanelData/Identification.lean) | 18 | (5.1.15), Anal. Ex. 5(a), 6, 7(a) (pp. 328, 356–358) |
| [`Propositions`](HAYPanelData/Propositions.lean) | 37 | Props 5.1, 5.3, (5.2.10)–(5.2.17), Anal. Ex. 3, 5(b), 7(b) (pp. 331–336, 355–358) |
| [`Hausman`](HAYPanelData/Hausman.lean) | 33 | (5.2.18)–(5.2.22), Prop 5.2, Appendix 5.A, Newey's Lemma A.5 (pp. 334–335, 346–350) |
| [`Growth`](HAYPanelData/Growth.lean) | 11 | §5.4, (5.4.1)–(5.4.11), footnote 6, RQs 5.4.1–5.4.2 (pp. 341–346) |
| [`Nickell`](HAYPanelData/Nickell.lean) | 15 | Anal. Ex. 4: the dynamic model, the exact Nickell bias (pp. 345, 356) |
| [`Unbalanced`](HAYPanelData/Unbalanced.lean) | 29 | §5.3, (5.3.1)–(5.3.10), Prop 5.4, RQs 5.3.1–5.3.3 (pp. 337–341) |
| [`GMMInterpretation`](HAYPanelData/GMMInterpretation.lean) | 31 | Anal. Ex. 2(b)–(h), 5(c): fixed effects as GMM (pp. 352–355, 357) |
| [`ReviewQuestions`](HAYPanelData/ReviewQuestions.lean) | 15 | (5.1.13)–(5.1.14), RQs 5.1.1–5.1.3, 5.2.1–5.2.6 (pp. 328–329, 336–337) |
| [`Instance`](HAYPanelData/Instance.lean) | 14 | Panels satisfying the assumptions; the counterexample to Appendix 5.A (i) |
| [`FixedEffectsRandomSample`](HAYPanelData/FixedEffectsRandomSample.lean) | 1 | Anal. Ex. 1(c): `E(η \| W) = 0`, `E(ηη' \| W) = σ_η²I_{Mn}` from i.i.d. sampling (pp. 351–352) |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```

`scripts/verify.py` builds the library, re-elaborates every source file from scratch, checks the
source conventions and the theorem counts of `proof-manifest.json`, and audits every declaration's
axioms (only `propext`, `Classical.choice` and `Quot.sound` are allowed). The last run's log is
[`verification/log.txt`](verification/log.txt).
