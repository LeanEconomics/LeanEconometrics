# Hansen Chapter 18: Difference in Differences, in Lean

This is the `Hansen/DifferenceInDifferences` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 18 of Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), pp. 654–669,
cited by the manuscript's printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

The project formalises the algebra and the identification argument of difference-in-differences
regressions. The saturated `2 × 2` regression reproduces the cell means and the double
difference, and in balanced panels it gives the same treatment coefficient as two-way fixed
effects with individual effects; this fails in unbalanced panels. Least squares with collinear
dummy variables is handled through the normal equations, without rank conditions.

**Theorem 18.1** is false as printed: a three-point example satisfies its four conditions while
the two-way within projection coefficient on the treatment is `θ + 1`. The corrected theorem,
with strict mean independence of the error given the controls, is proved through Hansen's
Theorem 2.12, as in the book. Further results are the rank counts behind the exclusion tests of
§18.4, the identification of unit-specific trend models (where the printed "`T ≥ 4`" is neither
necessary nor sufficient), the Moulton factor (false as restated in §18.9 without
cluster-constant regressors), and the singularity of the cluster-robust variance with a single
treated cluster. The five analytic exercises are formalised.

Every hypothesis bundle has a proved instance. The [corrections](docs/corrections.md) record the
printed errors, with Lean counterexamples to Theorem 18.1, the §18.9 Moulton formula and the
literal Exercise 18.1(a). The [source map](docs/source-map.md) locates every item.

The project depends on F1 (`EMFMatrixAlgebra`), Hayashi Chapter 1 (`HAYFiniteSampleOLS`) and
Hansen Chapters 2, 3, 4 and 17. The library contains **88 theorems**.

* **The `2 × 2` regression** (§18.2): saturated regressions reproduce cell means
  (`bsc_ols_of_cellMeans`), (18.1) (`eq_18_1`), the table of p. 656, Table 18.1.
* **Two-way fixed effects** (§18.2, Exercise 18.1): least squares with two families of
  dummies (`two_isLS_iff`, `two_theta_eq`), (18.3) (`eq_18_3`, `two_eq_18_1_eq_18_3`), and the
  unbalanced counterexample (`two_unbalanced`).
* **Identification** (§18.3): the population two-way within transformation, **Theorem 18.1**
  corrected (`theorem_18_1`) and its printed form refuted (`theorem_18_1_printed_false`).
* **Multiple units** (§18.4): the `N₂ − 1` and `N₁ − 1` interaction counts.
* **Trends** (§18.6): the exact collinearities of unit trends, identification of `θ`, and the
  generalised within transformation as Frisch–Waugh–Lovell.
* **Inference** (§18.9): the Moulton factor, the rank of the cluster-robust variance, and a
  single treated cluster.
* **Exercises 18.1–18.5.**

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [`Basics`](HANDifferenceInDifferences/Basics.lean) | 8 | Saturated regressions, (18.1), table of p. 656, Table 18.1 (pp. 654–656) |
| [`TwoWay`](HANDifferenceInDifferences/TwoWay.lean) | 18 | Least squares with dummies, (18.3)–(18.4), Exercise 18.1 (pp. 656, 666–667) |
| [`MultipleUnits`](HANDifferenceInDifferences/MultipleUnits.lean) | 6 | Exclusion-test rank counts (pp. 658–659) |
| [`Identification`](HANDifferenceInDifferences/Identification.lean) | 19 | Population (17.65), Theorem 18.1 corrected, counterexample, instance (pp. 657–658) |
| [`Trends`](HANDifferenceInDifferences/Trends.lean) | 11 | (18.6), identification with unit trends, overidentification, FWL (pp. 661–662) |
| [`Inference`](HANDifferenceInDifferences/Inference.lean) | 8 | Moulton factor, cluster-robust rank, single treated cluster (pp. 665–666) |
| [`Exercises`](HANDifferenceInDifferences/Exercises.lean) | 18 | Exercises 18.1–18.5 (pp. 666–668) |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```

`scripts/verify.py` builds the library, re-elaborates every module in a fresh audit file, checks
the inventory in `proof-manifest.json`, and audits the axioms of every theorem (only `propext`,
`Classical.choice` and `Quot.sound` are allowed).
