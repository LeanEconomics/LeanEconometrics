# Hayashi Chapter 3: Single-Equation GMM, in Lean

This is the `Hayashi/SingleEquationGMM` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 3 of Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), pp. 186–257, cited
by the book's printed pages; every formula was read from the page images. Run the commands below
from this directory. [Return to the library index](../../README.md).

The project proves the theory of linear single-equation GMM with ergodic stationary data, for any
finite numbers `K` of instruments and `L` regressors: identification (the rank and order
conditions), the GMM estimator in closed form as the unique minimiser of `J`, consistency and
asymptotic normality (Proposition 3.1), consistent estimation of the error variance and of `S`
(Propositions 3.2 and 3.4), the robust `t`, Wald and nonlinear Wald tests (Proposition 3.3), the
efficient weight `S⁻¹` and two-step efficient GMM (Proposition 3.5), Hansen's `J` test and the
`C` test (Propositions 3.6–3.7), the LR test for linear restrictions with `LR = W` (Proposition
3.8), 2SLS and Sargan's statistic under conditional homoskedasticity (Proposition 3.9), the
data-matrix algebra of 2SLS, the GMM Hausman principle, the endogeneity-bias examples of §§3.1,
3.2 and 3.9 as exact moment identities, all ten analytical exercises (including Staiger–Stock
weak instruments) and every review question that makes a claim. Assumptions 3.1–3.7 have proved
instances (i.i.d. Gaussian data, over-identified with an endogenous regressor, and just
identified). A printed slip in Analytical Exercise 10(e) is corrected with a Lean refutation of
the printed ordering; the [corrections](docs/corrections.md) list every departure, and the
[source map](docs/source-map.md) locates every item, including the nonlinear case of Proposition
3.8 and the Hausman–Taylor distribution theory, which are not formalised. The project depends on
F1, F3, F4, F5, F6, Hayashi Chapter 1 (`HAYFiniteSampleOLS`) and Chapter 2
(`HAYLargeSampleTheory`). The library contains **284 theorems**.

* **Setup and identification** (§3.3): the data, `gᵢ = xᵢεᵢ`, the sample moments and the GMM
  estimator (`gmmEst`), Assumptions 3.1–3.7 (`GMMAssumptions`, `Assumption35`–`Assumption37`),
  the key plims and CLT (`gset_plim_sxz`, `gset_plim_gbar`, `gset_clt`), identification
  (`ident_identified_iff`, `eq_3_3_5`) and Review Questions 3.3.1–3.3.9.
* **GMM defined** (§3.4): first-order conditions, uniqueness and the closed form (`eq_3_4_8`,
  `galg_argmin_unique`), the IV estimator (`eq_3_4_4`), sampling error (`eq_3_4_11`,
  `galg_gmmEst_sub`) and Review Questions 3.4.1–3.4.5.
* **Large-sample theory** (§3.5): Propositions 3.1–3.5 (`prop_3_1_a`–`prop_3_5`), efficient GMM
  (`eq_3_5_13`–`eq_3_5_16`, `gEff_two_step`), footnote 11, local power (`eq_3_5_20`) and Review
  Questions 3.5.1–3.5.8.
* **Testing overidentifying restrictions** (§3.6): Hansen's `J` (`prop_3_6`), the `C` statistic
  (`prop_3_7`) and Review Questions 3.6.1–3.6.4.
* **LR principle** (§3.7): the restricted estimator, `LR = W` and its limit for linear
  restrictions (`prop_3_8_c`, `prop_3_8_a_linear`), variable addition and Review Questions
  3.7.1–3.7.2.
* **Conditional homoskedasticity** (§3.8): `S = σ²Σ_xx`, 2SLS, Proposition 3.9 (`prop_3_9_a`–
  `prop_3_9_d`), (3.8.11), the data-matrix forms (3.8.3′)–(3.8.14) and (3.8.21), (3.8.18), and
  Review Questions 3.8.1–3.8.7.
* **Examples** (§§3.1, 3.2, 3.9): Working, Haavelmo, Friedman, the production function and
  Griliches' omitted-variable and errors-in-variables biases.
* **Analytical exercises 1–10**, with the weak-instrument limit laws of Exercise 10.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [`Setup`](HAYSingleEquationGMM/Setup.lean) | 20 | Data, GMM estimator, Assumptions 3.1–3.7, plims and CLT (§§3.3–3.4) |
| [`GMMAlgebra`](HAYSingleEquationGMM/GMMAlgebra.lean) | 15 | (3.4.4)–(3.4.11), Definition 3.1, RQ 3.4.2 (pp. 205–207) |
| [`Asymptotics`](HAYSingleEquationGMM/Asymptotics.lean) | 16 | Proposition 3.1, (3.5.3), RQs 3.4.5, 3.5.2–3.5.3 (pp. 208–210) |
| [`EstimatingS`](HAYSingleEquationGMM/EstimatingS.lean) | 13 | Propositions 3.2, 3.4, (3.5.4)–(3.5.6), Anal. Ex. 2 (pp. 210–212) |
| [`Testing`](HAYSingleEquationGMM/Testing.lean) | 13 | Proposition 3.3, test consistency, (3.5.17)–(3.5.20) (pp. 211–214) |
| [`Efficiency`](HAYSingleEquationGMM/Efficiency.lean) | 18 | Proposition 3.5, (3.5.11)–(3.5.16), two-step GMM, Anal. Ex. 1, 3, 4, RQ 3.5.4 |
| [`JTest`](HAYSingleEquationGMM/JTest.lean) | 16 | Proposition 3.6, (3.6.1)–(3.6.2), Anal. Ex. 5–6, RQs 3.6.1–3.6.2 (pp. 217–218) |
| [`Transform`](HAYSingleEquationGMM/Transform.lean) | 13 | Linear combinations of instruments, RQs 3.3.8, 3.5.8 |
| [`CTest`](HAYSingleEquationGMM/CTest.lean) | 12 | Proposition 3.7, Anal. Ex. 7, RQs 3.6.3–3.6.4 (pp. 218–221) |
| [`LRTest`](HAYSingleEquationGMM/LRTest.lean) | 14 | Proposition 3.8 (linear), (3.7.3)–(3.7.6), Anal. Ex. 8, RQs 3.7.1–3.7.2 |
| [`Homoskedasticity`](HAYSingleEquationGMM/Homoskedasticity.lean) | 25 | (3.8.1)–(3.8.11), Proposition 3.9, RQs 3.8.1, 3.8.2, 3.8.4, 3.8.5 (pp. 225–228) |
| [`Hausman`](HAYSingleEquationGMM/Hausman.lean) | 7 | Anal. Ex. 9, (3.8.18) |
| [`Instance`](HAYSingleEquationGMM/Instance.lean) | 26 | Gaussian models satisfying Assumptions 3.1–3.7 (over- and just identified) |
| [`TwoSLS`](HAYSingleEquationGMM/TwoSLS.lean) | 17 | (3.8.3′)–(3.8.14), (3.8.21)–(3.8.22), RQs 3.4.1, 3.5.5–3.5.7, 3.8.3, 3.8.6–3.8.7 |
| [`Identification`](HAYSingleEquationGMM/Identification.lean) | 16 | (3.3.4)–(3.3.5), RQs 3.3.1–3.3.7, 3.3.9, 3.4.3–3.4.4, 3.5.1 (pp. 200–204) |
| [`Examples`](HAYSingleEquationGMM/Examples.lean) | 25 | §§3.1, 3.2, 3.9: (3.1.3)–(3.2.14), (3.9.3), (3.9.7), RQs 3.1.1–3.2.3, 3.9.2 |
| [`WeakIV`](HAYSingleEquationGMM/WeakIV.lean) | 18 | Anal. Ex. 10 (a)–(f), printed (e) refuted, instance (pp. 249–250) |

## Build and verify

```bash
lake build
python3 scripts/verify.py > verification/log.txt 2>&1
tail -1 verification/log.txt
```

`verify.py` builds the library, elaborates all sources afresh with the standard linter set, and
audits every declaration's axioms (only `propext`, `Classical.choice` and `Quot.sound` are
allowed).
