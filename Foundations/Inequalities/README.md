# F2 Inequalities, in Lean

This is the `Foundations/Inequalities` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It is the
shared layer of probability and moment inequalities for the formalisations of Bruce E. Hansen,
*Econometrics* (Princeton University Press, 2022; cited by the manuscript's pages) and Fumio
Hayashi, *Econometrics* (Princeton University Press, 2000). Run the commands below from this
directory. [Return to the library index](../../README.md).

It covers Hansen's Appendix B (Useful Inequalities, pp. 979–998) in full: every numbered inequality
(B.1)–(B.52), with the book's proofs where it gives them and proofs of the results it defers to
*Probability and Statistics for Economists* (norm monotonicity, Kolmogorov's inequality). The new
material, absent from Mathlib, is Bernstein's inequality (scalar and vector), the Rademacher law and
the exponential, Khintchine and maximal Khintchine inequalities, symmetrisation,
Marcinkiewicz–Zygmund, Whittle's inequalities for linear and quadratic forms, Rosenthal,
von Bahr–Esseen, and the maximal inequalities of Kolmogorov and Billingsley, all for independent,
not necessarily identically distributed, summands. Khintchine's inequality for `r > 2` is proved
with the explicit constant `2(r/e)^{r/2}` instead of the book's Gaussian moment (a limit
argument); symmetrisation, Marcinkiewicz–Zygmund and Whittle's quadratic-form inequality are
proved on the original probability space (sign-vector averages and decoupling) instead of with
independent copies; von Bahr–Esseen is proved by an elementary pointwise inequality instead of
characteristic functions. Ten printed errors are corrected, with Lean counterexamples to the
Bernstein exponent, the two Rosenthal steps and the Whittle exponent, as recorded in
[corrections](docs/corrections.md); the [source map](docs/source-map.md) lists every item. The
project depends on F1 `MatrixAlgebra`. The library contains **162 theorems**.

* **Real numbers and vectors** (§§B.1–B.2): triangle, Jensen, geometric mean, `c_r` and norm
  monotonicity (`eq_B_1`–`eq_B_8`); `‖a‖ ≤ ∑|aⱼ|`, `c₂`, Hölder, Schwarz, Minkowski
  (`eq_B_9`–`eq_B_14`).
* **Matrices** (§B.3): Schwarz and triangle inequalities in the Frobenius and spectral norms
  (`eq_B_15_frobenius`, `eq_B_15_spectral`, `eq_B_16_*`), the trace and quadratic inequalities
  (`eq_B_17`, `eq_B_18`), strong Schwarz (`eq_B_19`), norm equivalence (`eq_B_20`) and the
  eigenvalue product inequality with real eigenvalues of `AB` (`eq_B_21`).
* **Probability** (§B.4): events (`eq_B_22`–`eq_B_25`), the tail formula (`eq_B_26`), Jensen and
  conditional Jensen (`eq_B_27`, `eq_B_28`), `E|E(Y|X)|^r ≤ E|Y|^r` (`eq_B_29`), Hölder,
  Cauchy–Schwarz, Minkowski and Lyapunov for random matrices (`eq_B_31`–`eq_B_35`), the matrix
  Cauchy–Schwarz inequality for any generalised inverse (`eq_B_33`), Markov, Chebyshev and the
  Gaussian tail (`eq_B_36`–`eq_B_39`).
* **Bernstein** (`eq_B_40`, `eq_B_41`, `bernstein_upper`).
* **Rademacher variables**: the law and its moment generating function (`rademacher`,
  `rademacher_mgf`), uniformity on sign vectors (`rademacher_integral_eq_radAvg`), the exponential
  inequality (`eq_B_43`), Khintchine (`eq_B_45`) and maximal Khintchine (`eq_B_46`).
* **Symmetrisation and moment inequalities**: independence as iterated integration
  (`symm_integral_indep`), symmetrisation (`eq_B_44`), Marcinkiewicz–Zygmund (`eq_B_47`), Whittle
  for linear and quadratic forms (`eq_B_48`, `eq_B_49`), Rosenthal (`eq_B_50`) and von
  Bahr–Esseen (`eq_B_42`).
* **Maximal inequalities**: Kolmogorov (`eq_B_51`) and Billingsley (`eq_B_52`).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [`RealNumbers`](EMFInequalities/RealNumbers.lean) | 12 | (B.1)–(B.8) |
| [`Vectors`](EMFInequalities/Vectors.lean) | 7 | (B.9)–(B.14), `p`-norms |
| [`Matrices`](EMFInequalities/Matrices.lean) | 12 | (B.15)–(B.21) |
| [`Probability`](EMFInequalities/Probability.lean) | 28 | (B.22)–(B.32), (B.34)–(B.39) |
| [`MatrixCauchySchwarz`](EMFInequalities/MatrixCauchySchwarz.lean) | 11 | (B.33), cross-moment matrices |
| [`Rademacher`](EMFInequalities/Rademacher.lean) | 20 | sign averages; (B.43), (B.45), (B.46) for fixed coefficients; (B.66) |
| [`RademacherVariables`](EMFInequalities/RademacherVariables.lean) | 13 | the Rademacher law; (B.43), (B.45), (B.46) |
| [`Symmetrization`](EMFInequalities/Symmetrization.lean) | 9 | independence and Jensen tools; (B.44), (B.47), (B.48) |
| [`Bernstein`](EMFInequalities/Bernstein.lean) | 6 | (B.40), (B.41), (B.54) |
| [`Maximal`](EMFInequalities/Maximal.lean) | 12 | (B.51), (B.52) |
| [`Rosenthal`](EMFInequalities/Rosenthal.lean) | 14 | (B.50), (B.80)–(B.82) |
| [`WhittleQuadratic`](EMFInequalities/WhittleQuadratic.lean) | 11 | (B.49), decoupling |
| [`VonBahrEsseen`](EMFInequalities/VonBahrEsseen.lean) | 7 | (B.42), (B.61), (B.64) |

## Build and verify

```bash
lake build
python3 scripts/verify.py
```

`scripts/verify.py` builds the library, elaborates all library sources afresh with the standard
linters, and audits every named declaration for axioms beyond `propext`, `Classical.choice` and
`Quot.sound`.
