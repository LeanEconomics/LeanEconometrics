# Hansen Chapter 25: Binary Choice, in Lean

This is the `Hansen/BinaryChoice` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 25 of Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), cited by the
manuscript's printed pages (pp. 811–828). Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 25 treats binary dependent variables: the response probability and the binary regression
error, linear probability, index, probit and logit models, the latent-variable interpretation
and what it identifies, the likelihood and its concavity, pseudo-true values, consistency and
misspecification-robust asymptotic normality of logit and probit (Theorems 25.1–25.4), covariance
estimation, marginal effects, IV probit and Chamberlain's conditional logit for panels. The
general m-estimator theory is cited from Hansen Ch 22 (`theorem_22_3`, `theorem_22_4`, F6), the
normal and Mills-ratio facts from F3, and the logit and probit score and Hessian algebra from
Hayashi Ch 7–8; Theorems 25.1–25.4 are proved by verifying every condition, with concrete
instances. New here: a log-concave density has a log-concave distribution function, uniqueness
of the pseudo-true value from strict concavity, the IV probit conditional law, the delta-method
distribution of estimated marginal effects, and the Chamberlain algebra. **Printed errors**
handled: `P[Yᵢₜ = 0 | Nᵢ = 0]` is `1`, not `0`; Exercise 25.14's outcome `Y*1{Y* > 0}` is not
binary; the symmetry of `H` on p. 818 belongs to the logit model (`H_probit` is not symmetric);
(25.8) is a maximiser; footnote 4's constant is `−½ log(2π)`; the proof of Theorem 25.4 drops a
cross term (corrected bound `2E‖X‖² + 2‖β‖²E‖X‖⁴`); and with `σ_ε²` free the IV probit parameter
is not identified (`σ_ε² = 1 − ρ²σ₂²` restores identification). Departures are in
[corrections](docs/corrections.md). The library contains **178 theorems**.

* **Models** (§§25.2–25.4): (25.1)–(25.2) with `condExp`/`condVar` (`eq_25_1`, `eq_25_2`), the
  response models (`models_*`), the latent model and identification (`latent_*`, `eq_25_4`,
  `eq_25_4_not_identified`, `latent_normal_wlog`).
* **Likelihood** (§25.5): (25.5)–(25.7), `h` and `H` for logit and probit (`lik_logit_h`,
  `lik_probit_h`), `lik_logconcave_cdf`, global concavity and uniqueness of the MLE
  (`lik_logit_concave`, `lik_probit_concave`).
* **Pseudo-true values** (§25.6): (25.8) by the KL inequality (`eq_25_8`), (25.9)–(25.11),
  `pt_HProbit_not_symm`.
* **Asymptotics** (§§25.7, 25.14): Theorems 25.1–25.4 (`theorem_25_1` … `theorem_25_4`, with
  instances), (25.12)–(25.15), the proof bounds (`proof_25_*`), Exercise 25.8.
* **Covariance estimation and marginal effects** (§§25.8–25.9): `qHat`, `omegaHat`, `vHat`;
  `me_delta_eq`, `me_ame`, `me_poly`, `me_delta`.
* **IV probit** (§25.12): `ivp_decomp`, `eq_25_16`, `ivp_condDistrib`, `ivp_prob`, `ivp_loglik`,
  `ivp_not_identified`, `ivp_identified`.
* **Binary panel data** (§25.13): `panel_odds_ratio`, `panel_cond_one`, `panel_cond_zero`,
  `panel_loglik`, `panel_time_invariant`.
* **Exercises** 25.1–25.14 (analytic parts).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| `HANBinaryChoice/Models.lean` | 20 | §§25.2–25.4: (25.1)–(25.2), response models, latent model, (25.4) |
| `HANBinaryChoice/Likelihood.lean` | 27 | §25.5: (25.5)–(25.7), logit/probit `h`, `H`, log-concavity, MLE uniqueness |
| `HANBinaryChoice/PseudoTrue.lean` | 15 | §25.6: (25.8)–(25.11), pseudo-true values |
| `HANBinaryChoice/Consistency.lean` | 20 | §25.7, §25.14: Theorems 25.1–25.2, (25.17), instances |
| `HANBinaryChoice/Variance.lean` | 21 | §§25.7–25.8, §25.14: (25.12)–(25.15), covariance estimators, proof bounds |
| `HANBinaryChoice/Normality.lean` | 24 | §25.7, §25.14: Theorems 25.3–25.4, Exercise 25.8, instances |
| `HANBinaryChoice/MarginalEffects.lean` | 7 | §25.9: marginal effects, AME, delta method |
| `HANBinaryChoice/IVProbit.lean` | 11 | §25.12: (25.16), conditional law, likelihood, identification |
| `HANBinaryChoice/Panel.lean` | 12 | §25.13: Chamberlain's conditional logit |
| `HANBinaryChoice/Exercises.lean` | 21 | Exercises 25.1–25.14 |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```
