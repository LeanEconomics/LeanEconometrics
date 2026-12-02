# Hansen Chapter 13: Generalized Method of Moments, in Lean

This is the `Hansen/GMM` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 13 of Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), cited by the
manuscript's printed pages (pp. 414–443). Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 13 treats the generalized method of moments: moment equation models and method of
moments estimators, the GMM criterion (Definition 13.1), linear GMM (Theorems 13.1–13.2), its
asymptotic distribution and efficiency (Theorems 13.3–13.6), estimation of the efficient weight
(Theorem 13.7), covariance and cluster estimators, Wald tests (Theorem 13.8), restricted GMM
(Theorems 13.9–13.11), constrained and multivariate regression, the distance test (Theorems
13.12–13.13), continuously-updated GMM, the overidentification, subset and endogeneity tests
(Theorems 13.14–13.17), nonlinear GMM (Proposition 13.1), bootstrap recentring and conditional
moment models. Following the programme's decision 1, the asymptotic theorems are corollaries of
Hayashi's single-equation GMM results (Chapter 3), of Hansen Chapter 8's minimum distance theory
and of F6's extremum-estimator theory, through Hansen Chapter 12's bridges from Assumption 12.2 to
Hayashi's ergodic stationary assumptions; Gaussian over- and just-identified designs show the
hypotheses satisfiable. New here are the method-of-moments algebra of §13.3, the linear GMM
algebra in data form, the **corrected efficiency theorem** (Theorem 13.5's strict inequality is
false; equality holds iff `Q'W = MQ'Ω⁻¹` for a nonsingular `M`, with Lean counterexamples), the
centred weight estimator and Theorem 13.7, the cluster algebra, Theorem 13.11 for nonlinear
restrictions, the Hall–Horowitz recentring identities and the optimal-instrument = GLS identity.
Printed errors and departures are in [corrections](docs/corrections.md).
The library contains **134 theorems**.

* **Moment models** (§§13.2–13.4): method of moments estimators of the examples (`mme_*`),
  `J ≥ 0`, Definition 13.1 (`IsGMMEst`), GMM = MME when just identified (`mme_gmm_iff_mme`).
* **Linear GMM** (§§13.5–13.6): Theorem 13.1 (`theorem_13_1`), scale invariance (`glin_scale`),
  Theorem 13.2 (`theorem_13_2`).
* **Asymptotics** (§§13.7, 13.12, 13.14): Theorem 13.3 (`theorem_13_3`), (13.10), Theorem 13.8
  (`theorem_13_8`).
* **Efficiency** (§§13.8–13.9): Theorems 13.4–13.6 and the corrected Theorem 13.5
  (`theorem_13_5_eq_iff`, `theorem_13_5_printed_false`).
* **Weights** (§§13.10–13.13): (13.8)–(13.9), Theorem 13.7, (13.11), clustering.
* **Restricted GMM** (§§13.15–13.18): (13.16)–(13.22), Theorems 13.9–13.11.
* **Tests** (§§13.19–13.24): Theorems 13.12–13.17, CU-GMM.
* **Nonlinear GMM, bootstrap, conditional moments** (§§13.25–13.27): Proposition 13.1.
* **Exercises** 13.1–13.26 (analytic parts).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| `HANGMM/Moments.lean` | 21 | §§13.2–13.4: method of moments examples, Definition 13.1, GMM = MME |
| `HANGMM/Linear.lean` | 11 | §§13.5–13.6: Theorems 13.1–13.2, scale invariance |
| `HANGMM/Asymptotics.lean` | 8 | §§13.7, 13.12, 13.14: Theorem 13.3, (13.10), Theorem 13.8 |
| `HANGMM/Efficiency.lean` | 12 | §§13.8–13.9: Theorems 13.4–13.6, corrected Theorem 13.5 and counterexamples |
| `HANGMM/Weight.lean` | 16 | §§13.10–13.13: (13.8)–(13.9), Theorem 13.7, (13.11), clustering |
| `HANGMM/Restricted.lean` | 17 | §§13.15–13.18: (13.16)–(13.22), Theorems 13.9–13.11, constrained and multivariate regression |
| `HANGMM/Tests.lean` | 10 | §§13.19–13.24: Theorems 13.12–13.17, CU-GMM |
| `HANGMM/Nonlinear.lean` | 9 | §§13.25–13.27: Proposition 13.1 and instance, bootstrap recentring, optimal instruments |
| `HANGMM/Instance.lean` | 7 | non-vacuity: over- and just-identified Gaussian designs |
| `HANGMM/Exercises.lean` | 23 | Exercises 13.1–13.26 (analytic parts) |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```
