# Hayashi Chapter 4: Multiple-Equation GMM, in Lean

This is the `Hayashi/MultipleEquationGMM` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 4 of Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), pp. 258–322, cited
by the book's printed pages; every formula was read from the page images. Run the commands below
from this directory. [Return to the library index](../../README.md).

The project proves the theory of linear multiple-equation GMM for any finite number of equations,
each with its own finite numbers of instruments and regressors (dependent index types). Chapter
3's results carry over through an abstract *linear GMM structure* (`LinGMM`), of which the
system with separate coefficients (block-diagonal `S_xz`) and the system with common
coefficients (stacked `S_xz`) are instances: identification, consistency and asymptotic normality,
robust tests of cross-equation restrictions, efficient GMM, Hansen's `J`, the `C` and LR tests,
and the asymptotic bias of joint estimation under misspecification. On top of this the project
proves Propositions 4.1–4.7: consistent estimation of the error covariances and of `S`,
single- versus multiple-equation estimation, FIVE, 3SLS, SUR, the multivariate regression,
random effects and pooled OLS, with the Kronecker algebra of (A.11)–(A.15) on stacked indices.
§4.7's translog factor-demand system is formalised as calculus and linear algebra (homogeneity,
symmetry, adding up, the singular error covariance), with three printed slips corrected. All
eleven analytical exercises and every review question that makes a claim are proved; the
conditional-moment step of Analytical Exercise 3(b) rests on F3's conditional independence lemma
for random samples. Assumptions 4.1–4.7,
the SUR assumption and Assumption 4.4′ have proved instances (i.i.d. Gaussian data, with an
endogenous regressor). The [corrections](docs/corrections.md) list every departure and printed
error, and the [source map](docs/source-map.md) locates every item. The project depends on F1
(`EMFMatrixAlgebra`), F6 (`EMFExtremumEstimators`), Hayashi Chapter 1 (`HAYFiniteSampleOLS`),
Chapter 2 (`HAYLargeSampleTheory`) and Chapter 3 (`HAYSingleEquationGMM`), and through them F3–F5.
The library contains **340 theorems**.

* **Linear GMM** (§4.3, Table 4.1): Propositions 3.1, 3.3 and 3.5–3.8 for every linear GMM
  structure, and the bias formula (4.4.4) (`lgmm_consistent` … `lgmm_lr`, `lgmm_bias`).
* **The model** (§§4.1–4.2): Assumptions 4.1–4.7 (`MEAssumptions`, `Assumption44`–`Assumption47`),
  identification (`eq_4_1_10`, `me_rank_iff`), (4.1.8)–(4.2.6), the key limits and the reduction
  to linear GMM (`me_linGMM`, `cc_linGMM`).
* **Large-sample theory** (§4.3): Propositions 4.1–4.2 (`prop_4_1`, `prop_4_2`), efficient and
  two-step GMM (`eq_4_3_3`, `eq_4_3_4`, `mgmm_two_step`), the `J`, `C` and LR tests.
* **Single vs. multiple equations** (§4.4): (4.4.1)–(4.4.4), Proposition 4.3.
* **Conditional homoskedasticity** (§4.5): FIVE and Proposition 4.4; 3SLS and Proposition 4.5;
  SUR and Proposition 4.6; the multivariate regression.
* **Common coefficients** (§4.6): Assumption 4.4′, random effects and Proposition 4.7, pooled OLS,
  the "beautified" formulas, the restriction that isn't.
* **Factor demands** (§4.7): the translog cost function, (4.7.1)–(4.7.17).
* **Analytical Exercises 1–11** and **Review Questions** for §§4.4–4.7; Exercise 3(b)'s
  `E(εε' | Z) = Σ ⊗ Iₙ` for an i.i.d. sample (`exercise_4_3_b`, from F3's `cei_sample_errors_vec`).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [`LinearGMM`](HAYMultipleEquationGMM/LinearGMM.lean) | 28 | Linear GMM structures: Props 3.1, 3.3, 3.5–3.8, (4.4.4) (pp. 268–270, 274) |
| [`Setup`](HAYMultipleEquationGMM/Setup.lean) | 32 | Assumptions 4.1–4.7, 4.4′, (4.1.4)–(4.2.6), (4.6.3)–(4.6.5) (pp. 259–268, 287) |
| [`Asymptotics`](HAYMultipleEquationGMM/Asymptotics.lean) | 22 | §4.3, Props 4.1–4.2, Anal. Ex. 6 (pp. 268–271) |
| [`SingleVsMultiple`](HAYMultipleEquationGMM/SingleVsMultiple.lean) | 15 | (4.4.1)–(4.4.4), Prop 4.3, RQ 4.4.1 (pp. 271–274) |
| [`FIVE`](HAYMultipleEquationGMM/FIVE.lean) | 15 | (4.5.1)–(4.5.4), Prop 4.4 (pp. 274–276) |
| [`ThreeSLS`](HAYMultipleEquationGMM/ThreeSLS.lean) | 31 | Kronecker products, (4.5.5)–(4.5.17), Prop 4.5, SUR identities (pp. 276–281) |
| [`SUR`](HAYMultipleEquationGMM/SUR.lean) | 15 | Prop 4.6, multivariate regression, RQs 4.5.5, 4.5.7, 4.5.8(b), 4.5.10 (pp. 279–286) |
| [`CommonCoefficients`](HAYMultipleEquationGMM/CommonCoefficients.lean) | 16 | Footnote 8, (4.6.6)–(4.6.9), Prop 4.7 (pp. 286–290) |
| [`PooledOLS`](HAYMultipleEquationGMM/PooledOLS.lean) | 14 | (4.6.11)–(4.6.14), Anal. Ex. 11, RQ 4.6.7(b) (pp. 290–291, 316) |
| [`Beautify`](HAYMultipleEquationGMM/Beautify.lean) | 21 | (4.6.15)–(4.6.19), RQs 4.6.1, 4.6.4–4.6.7(a) (pp. 292–296) |
| [`FactorDemand`](HAYMultipleEquationGMM/FactorDemand.lean) | 31 | §4.7, footnotes 9–12, RQs 4.7.1–4.7.4 (pp. 296–307) |
| [`Instance`](HAYMultipleEquationGMM/Instance.lean) | 18 | Models satisfying Assumptions 4.1–4.7, SUR and 4.4′ |
| [`Exercises`](HAYMultipleEquationGMM/Exercises.lean) | 43 | Anal. Ex. 1, 2, 7, 10: data matrices and Kronecker products (pp. 308–316) |
| [`ReviewQuestions`](HAYMultipleEquationGMM/ReviewQuestions.lean) | 17 | RQs 4.5.1–4.5.4, 4.5.6, 4.5.8(a), 4.5.9, 4.6.2–4.6.3 (pp. 283–286, 294) |
| [`ExercisesB`](HAYMultipleEquationGMM/ExercisesB.lean) | 21 | Anal. Ex. 3, 4, 5, 9 (pp. 310–315) |
| [`SURRandomSample`](HAYMultipleEquationGMM/SURRandomSample.lean) | 1 | Anal. Ex. 3(b): `E(ε \| Z) = 0`, `E(εε' \| Z) = Σ ⊗ Iₙ` for an i.i.d. sample (p. 311) |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```

`scripts/verify.py` builds the library, re-elaborates every source file from scratch, checks the
source conventions and the theorem counts of `proof-manifest.json`, and audits every declaration's
axioms (only `propext`, `Classical.choice` and `Quot.sound` are allowed). The last run's log is
[`verification/log.txt`](verification/log.txt).
