# Hansen Chapter 27: Censoring and Selection, in Lean

This is the `Hansen/CensoringSelection` proof project in LeanEconometrics. It covers Chapter 27 of
Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), cited by the manuscript's
printed pages (853–869). Run the commands below from this directory.

The chapter studies censored, truncated and selected samples: the Tobit model and its censored and
truncated regression functions, the bias of least squares (Greene's formula), Tobit maximum
likelihood with Olsen's concave reparameterisation, nonparametric identification and Powell's
censored quantiles (CLAD, CQR), sample selection bias, Heckman's model and nonparametric
selection, and Honoré's panel Tobit symmetry. The truncated-normal moments, Mills-ratio facts and
Gaussian conditioning come from Foundations F3, the Tobit density and concavity from Hayashi
Chapter 8, quantile equivariance from Hansen Chapter 24 and the extremum-estimator theory from F6.
Ten printed errors and imprecisions are corrected, with Lean counterexamples to the Heckman
conditional variance, the Tobit Hessian's definiteness, the identification argument for `m(x)`
and Honoré's symmetry without exchangeability; see [corrections](docs/corrections.md) and the
[source map](docs/source-map.md). The library contains **257 theorems**.

* **Censored regression functions** (§§27.2–27.3): (27.1), the censoring probability
  (`cens_prob`), (27.2) and (27.3) (`eq_27_2`, `eq_27_3`), `m* < m < m#` (`cens_mean_order`) and
  the attenuated slopes (`cens_hasFDerivAt_censored`, `cens_hasFDerivAt_truncated`).
* **Greene's formula** (§27.4): Goldberger's identity (`greene_goldberger`), the projection step
  (`greene_cross`) and (27.4) (`eq_27_4`), with an instance (`greene_instance`).
* **Tobit** (§27.5): distribution function and mixed density (`tobit_cdf`, `tobit_density`), the
  log likelihood (`tobit_loglik`), (27.5) (`eq_27_5`), global concavity (`tobit_olsen_concave`),
  the Hessian (`tobit_hess_nsd`, `tobit_hess_nd`), consistency of the MLE (`tobit_consistent`,
  `tobit_consistent_model`) and its asymptotic normality with the information matrix equality
  (`tobit_asymptotic_normality`, with instances).
* **Identification, CLAD and CQR** (§§27.6–27.7): `ident_np`, `ident_intercept_not_identified`,
  `censored_quantile`, `clad_median`, `cqr_isMinOn`, `cqr_not_convex`.
* **Sample selection** (§§27.9, 27.11): `sel_cef`, `eq_27_6`, `sel_no_bias_iff`,
  `sel_propensity`, (27.8)–(27.10) (`eq_27_8`, `eq_27_9`, `eq_27_10`).
* **Heckman's model** (§27.10): (27.7) (`eq_27_7`), the conditional law of `S*` given `Y`
  (`heck_condDistrib`), the joint density and likelihood (`heck_joint`, `heck_loglik`), the
  Heckit moment (`heckit_moment`), the generated-regressor variance (`heckit_avar_block`), and
  consistency and asymptotic normality of the Heckit two-step estimator as stacked GMM
  (`heckit_consistent`, `heckit_asymptotic_normality`, `heckit_avar_generated`, with an instance).
* **Panel data** (§27.12): Honoré's symmetry (`honore_symmetry`).
* **Exercises**: 27.1–27.8 (`exercise_27_1` … `exercise_27_8`); 27.9–27.11 are empirical.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| `Censoring` | 14 | (27.1)–(27.3), censoring probability, mean ordering, slopes |
| `Greene` | 13 | Goldberger's identity, Greene's formula (27.4), instance |
| `Tobit` | 14 | Tobit cdf, density, log likelihood, (27.5), concavity, Hessian |
| `TobitConsistency` | 14 | consistency of the Tobit MLE (F6 Proposition 7.6), instance |
| `TobitNormality` | 67 | asymptotic normality of the Tobit MLE (F6 Proposition 7.9), `E y² < ∞`, instance |
| `Identification` | 15 | nonparametric identification, censored quantiles, CLAD/CQR |
| `Selection` | 15 | selection bias (27.6), Exercise 27.7, (27.8)–(27.10) |
| `Heckman` | 10 | (27.7), conditional law, joint density, likelihood, Heckit moment |
| `HeckitVariance` | 4 | just-identified sandwich, generated-regressor variance |
| `HeckitAsymptotics` | 75 | Heckit as stacked GMM: identification, consistency, normality, instance |
| `Panel` | 5 | Honoré's symmetry and counterexamples |
| `Exercises` | 11 | Exercises 27.1–27.6 |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```

`verify.py` builds the library, elaborates all sources afresh and audits every declaration's
axioms (only `propext`, `Classical.choice` and `Quot.sound` are allowed).
