# Hansen Chapter 17: Panel Data, in Lean

This is the `Hansen/PanelData` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 17 of Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), pp. 601–653,
cited by the manuscript's printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

The project formalises linear panel data models. Panels may be unbalanced: individual `i` is
observed in its own finite set of periods. It covers the following estimators: pooled, random
effects (GLS), fixed effects (within), first-difference, dummy-variable, between, and feasible GLS
by quasi-demeaning.

Their finite-sample properties are proved conditional on the regressors, in Hayashi's fixed-`X`
form. These include unbiasedness, the variance formulas (17.11)–(17.13), (17.24), (17.27) and
(17.28), the unbiasedness of `σ̂_ε²` with `n − N − k`, and Stock and Watson's bias-corrected
heteroskedasticity-robust covariance, in its balanced and unbalanced forms.

The large-sample results hold with `T` fixed and `N → ∞`. Theorems 17.2 and 17.3 are corollaries
of Hayashi Chapter 5's fixed-effects engine and of its Proposition 5.4. Theorem 17.4 (fixed-effects
2SLS) is new, since the book omits its proof.

Further results are fixed-effects IV as 2SLS on within data, the GMM interpretation of fixed
effects, two-way demeaning, time-invariant regressors and Hausman–Taylor, and the dynamic panel
results. The dynamic panel results include the Nickell bias with a corrected general formula,
Anderson–Hsiao consistency, the Arellano–Bond and Blundell–Bond moment conditions, the weak-IV
reduced form, and forward orthogonal deviations. All fourteen analytic exercises are formalised.

Every hypothesis bundle has a proved instance built from Gaussian data. The
[corrections](docs/corrections.md) record the printed errors, with Lean counterexamples to
(17.12), (17.86) and Exercise 17.3. The [source map](docs/source-map.md) locates every item.

The project depends on F1, F3 and F4 (`EMFMatrixAlgebra`, `EMFSamplingDistributions`,
`EMFAsymptotics`), on Hayashi Chapters 1, 3 and 5 (`HAYFiniteSampleOLS`, `HAYSingleEquationGMM`,
`HAYPanelData`), and on Hansen Chapters 4, 7, 12 and 13. The library contains **303 theorems**.

* **Panel notation and fixed effects** (§§17.2–17.4, 17.8–17.11, 17.16–17.17): stacking,
  `M_D = diag{Mᵢ}` (`pnl_annMat_D`), (17.19)–(17.22), the within estimator and (17.35), and
  **Theorem 17.1** (`theorem_17_1`, by Frisch–Waugh–Lovell), together with (17.51)–(17.52).
* **Random effects and FGLS** (§§17.5–17.6, 17.15): the covariance implied by Assumption 17.1,
  equicorrelation, (17.11)–(17.13), and (17.45)–(17.47).
* **Fixed-effects moments** (§§17.9, 17.12, 17.22–17.23): (17.24)–(17.28), (17.37), the cluster
  estimator, and Stock and Watson (17.56)–(17.62).
* **Differencing** (§§17.10, 17.43): (17.29)–(17.31), `D'(DD')⁻¹D = M`, GLS on any
  effect-eliminating transformation equals fixed effects, and forward orthogonal deviations.
* **Between estimator** (§17.14): `β̂_be`, `β̃_be`, `V_be`, the harmonic-mean `σ_b²`, and
  (17.42)–(17.44).
* **Asymptotics** (§§17.19–17.21): **Theorems 17.2 and 17.3**, with (17.54).
* **Instrumental variables** (§§17.28–17.31): fixed-effects 2SLS and **Theorem 17.4**.
* **Time-invariant regressors and two-way effects** (§§17.18, 17.27, 17.32–17.33).
* **Dynamic panels** (§§17.36–17.42): (17.83)–(17.102).
* **Exercises 17.1–17.14.**

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [`Basics`](HANPanelData/Basics.lean) | 26 | Stacking, within operator, pooled and FE estimators, Theorem 17.1, (17.19)–(17.22), (17.35), (17.51)–(17.52) (pp. 602–615, 620) |
| [`RandomEffects`](HANPanelData/RandomEffects.lean) | 30 | Assumption 17.1, (17.11)–(17.13), FGLS (17.45)–(17.47) (pp. 604–607, 619) |
| [`FixedEffects`](HANPanelData/FixedEffects.lean) | 38 | (17.24)–(17.28), (17.37)–(17.40), Stock–Watson (17.56)–(17.62), Exercises 17.2–17.3 (pp. 611–616, 626–628) |
| [`Differencing`](HANPanelData/Differencing.lean) | 31 | (17.29)–(17.31), GLS-FD = FE, Exercise 17.6, (17.111)–(17.112) (pp. 612–613, 649) |
| [`Between`](HANPanelData/Between.lean) | 20 | (17.41)–(17.44), between estimators (pp. 617–618) |
| [`TimeInvariant`](HANPanelData/TimeInvariant.lean) | 16 | (17.53), (17.65)–(17.66), §17.32, Exercise 17.14 (pp. 621–622, 630, 634–637) |
| [`Exercises`](HANPanelData/Exercises.lean) | 13 | Exercises 17.1, 17.4, 17.5, 17.7, 17.8, 17.10–17.13 (pp. 651–652) |
| [`Asymptotics`](HANPanelData/Asymptotics.lean) | 44 | Assumptions 17.2–17.3, Theorems 17.2–17.3, (17.54), Exercise 17.9 (pp. 622–626) |
| [`Instrumental`](HANPanelData/Instrumental.lean) | 20 | (17.69), §§17.28–17.31, Assumption 17.4, Theorem 17.4 (pp. 631–634) |
| [`Dynamic`](HANPanelData/Dynamic.lean) | 65 | (17.83)–(17.102), Definition 17.2 (pp. 639–647) |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```

`scripts/verify.py` builds the library, re-elaborates every module in a fresh audit file, checks
the inventory in `proof-manifest.json`, and audits the axioms of every theorem (only `propext`,
`Classical.choice` and `Quot.sound` are allowed).
