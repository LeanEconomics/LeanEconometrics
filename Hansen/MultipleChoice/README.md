# Hansen Chapter 26: Multiple Choice, in Lean

This is the `Hansen/MultipleChoice` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 26 of Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), cited by the
manuscript's printed pages (pp. 829–852). Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 26 treats multinomial responses: multinomial and conditional logit, the generalized
extreme value (GEV) distribution and McFadden's Theorem 26.1, IIA, nested logit (Theorem 26.2),
mixed logit, simple and general multinomial probit (Theorem 26.3), ordered response, count data,
and the BLP demand model. The step (26.27) shared by the three proofs is proved once, for any
law on `ℝ^J` whose distribution function has a continuous partial derivative, without a joint
density; Theorems 26.1–26.3 follow as statements about random vectors. The logit-from-Gumbel
results are cited from AKMM's SovereignDefault project, the normal c.d.f. from F3, and the
binary latent model from Hansen Ch 25. **Printed errors** handled: the BLP shares omit the outside
good (as printed `P̃(δ + c1) = P̃(δ)`, so the share map is not one-to-one); the shares are not
increasing in every element of `δ`; `E[V_jV_ℓ | X]` omits `var(ε_j)` on the diagonal; counts are
nonnegative, not positive; "mixed probit" is mixed Poisson; `θ` includes `α`, not `η`; and the
notation slip in the proof of Theorem 26.3. The existence of a GEV law with `τ < 1` is not
constructed (stated hypotheses have the `τ = 1` instance). Departures are in
[corrections](docs/corrections.md). The library contains **164 theorems**.

* **Logit** (§§26.2–26.3): `logitProb`, bounds and shift invariance, Definitions 26.1–26.2
  (`def_26_1`, `gevCDF`, `gev_one_dim`, `gev_tau_one`), Theorem 26.1 for i.i.d. errors
  (`theorem_26_1_iid`), log-sum-exp convexity and likelihood concavity
  (`logit_loglik_concave`), marginal effects (26.4) (`eq_26_4`).
* **GEV and (26.27)** (§§26.3, 26.13): `gev_hasDerivAt`, `eq_26_27_gev`, `theorem_26_1`,
  `theorem_26_1_tau_not_identified`; the general (26.27) `cfc_choice_prob` and
  `theorem_26_1_law`.
* **Nested logit** (§26.6): (26.13) as a product of GEVs (`eq_26_13_prod`), Theorem 26.2
  (`theorem_26_2`, `theorem_26_2_law`), red bus/blue bus resolved (`nested_red_blue_limit`).
* **Conditional logit and IIA** (§§26.4–26.5): (26.8)–(26.11), symmetry and signs of the AMEs,
  IIA, red bus/blue bus.
* **Mixed logit** (§26.7): (26.14), the simulator's almost-sure convergence, the corrected error
  covariance (`mixed_cov`).
* **Multinomial probit** (§§26.8–26.9): Theorem 26.3 (`theorem_26_3`), (26.20) (`eq_26_20`),
  the free-parameter count.
* **Ordered response** (§26.10) and **count data** (§26.11): ordered probabilities and marginal
  effects; Poisson mean and variance, the Poisson regression score, Hessian and concavity, the
  pseudo-true first-order condition and maximiser, the negative binomial mixture.
* **BLP** (§26.12): the printed counterexample, logit inversion, uniqueness, and convergence of
  the iteration (26.26) (`blp_iterate_tendsto`).
* **Exercises** 26.1–26.11 (analytic parts).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| `HANMultipleChoice/Logit.lean` | 23 | §§26.2–26.3: logit, Definitions 26.1–26.2, Theorem 26.1 (`τ = 1`), likelihood, (26.4)–(26.5) |
| `HANMultipleChoice/GEV.lean` | 13 | §§26.3, 26.13: `F_j` of (26.3), (26.27) for GEV, Theorem 26.1, `τ` not identified |
| `HANMultipleChoice/ChoiceFromCDF.lean` | 5 | §26.13: (26.27) for any law, Theorem 26.1 for random vectors |
| `HANMultipleChoice/NestedLogit.lean` | 22 | §26.6: (26.13), Theorem 26.2, nested red bus/blue bus |
| `HANMultipleChoice/ConditionalLogit.lean` | 18 | §§26.4–26.5: (26.8)–(26.11), AME signs, IIA |
| `HANMultipleChoice/MixedLogit.lean` | 8 | §26.7: (26.14), simulator, error covariance |
| `HANMultipleChoice/Probit.lean` | 8 | §§26.8–26.9: Theorem 26.3, (26.20), parameter count |
| `HANMultipleChoice/Ordered.lean` | 11 | §26.10: ordered response |
| `HANMultipleChoice/CountData.lean` | 20 | §26.11: Poisson regression, negative binomial |
| `HANMultipleChoice/BLP.lean` | 23 | §26.12: BLP inversion and (26.26) |
| `HANMultipleChoice/Exercises.lean` | 13 | Exercises 26.1–26.11 |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```
