# Hayashi Chapter 10: Cointegration, in Lean

This is the `Hayashi/Cointegration` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 10 of Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), pp. 623–669,
cited by the book's printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 10 studies vector I(1) systems whose elements are cointegrated. It states no
propositions; its formalisable content is the algebra of matrix lag polynomials and some `L²`
projection algebra, and it names the Granger representation theorem without proof. Here the
multivariate Beveridge–Nelson decomposition, the rank characterisation of cointegration, the
triangular, VAR and VECM representations, Johansen's likelihood algebra and the bivariate DOLS
projection algebra are proved, and the **Granger representation theorem is proved** in its
finite-order VAR form, with an instance (Example 10.4). The book's appeal to the Engle–Yoo
factorisation for `rank Φ(1) = h` is replaced by a direct proof. Three printed review questions
need unstated conditions (`γ ≠ 0` twice, `ρ ≠ 0`); they are corrected with counterexamples in
[corrections](docs/corrections.md). The cited asymptotics (spurious regression, residual-based
tests, SOLS/DOLS limits, Johansen's tests) and the empirical §10.5 are listed in the
[source map](docs/source-map.md). The project depends on Ch 9 (`UnitRoots`) for the scalar
Beveridge–Nelson decomposition and on F5 (`ErgodicStationary`) for filters and geometric bounds.
The library contains **139 theorems**.

* **Matrix lag series** (§10.1): one-summability (footnote 1), `Ψ(1)`, evaluation at `L = 1`
  multiplicative on absolutely summable series (`lagOne_mul`), geometric bounds for inverses of
  stable polynomials (`serGeom_inv_poly`), and the multivariate BN identity (10.1.14)
  (`eq_10_1_14`).
* **Vector I(1) systems** (§10.1): (10.1.15)–(10.1.16) (`eq_10_1_15`, `eq_10_1_16`) and
  (10.1.19)–(10.1.24) along paths.
* **Cointegration rank** (§10.1): (10.1.22) (`eq_10_1_22`), `h < n`, positive definite long-run
  variance iff not cointegrated (`coint_not_iff_lrv_posDef`), subsystems, (10.1.25)
  (`eq_10_1_25`), (10.1.26) (`eq_10_1_26`).
* **Triangular representation** (§10.2): (10.2.6) (`eq_10_2_6`), (10.2.8) (`eq_10_2_8`).
* **VAR and VECM** (§10.2): (10.2.13)–(10.2.28) (`eq_10_2_13`, `eq_10_2_22`, `eq_10_2_27`,
  `var_lag_decomp`), (10.2.18), (10.2.20) (`eq_10_2_20`) and (10.2.21) (`eq_10_2_21`).
* **Granger representation theorem** (p. 639): `granger_representation`, `granger_var`,
  instance `example_10_4_granger`.
* **Johansen's likelihood** (§10.2): (10.2.33)–(10.2.38) (`eq_10_2_37`, `eq_10_2_35_recover`).
* **DOLS algebra** (§10.4): (10.4.3)–(10.4.7), (10.4.11), (10.4.15).
* **Examples 10.1–10.4 and Review Questions** 10.1.1–10.1.5 and 10.2.1–10.2.4.

## Library map

| Module | Theorems | Contents |
| --- | --- | --- |
| [LagSeries](HAYCointegration/LagSeries.lean) | 43 | Matrix lag series, `Ψ(1)`, geometric bounds, (10.1.14), evaluation identities (Hayashi §10.1, pp. 625–628) |
| [CointRank](HAYCointegration/CointRank.lean) | 16 | Cointegrating vectors and rank, (10.1.22)–(10.1.25), RQs 10.1.4–10.1.5, (10.2.6) (§§10.1–10.2, pp. 629–635) |
| [BNVector](HAYCointegration/BNVector.lean) | 8 | (10.1.15)–(10.1.24) along paths, (10.2.8), uniqueness of `γ` (pp. 625–635, 650) |
| [Granger](HAYCointegration/Granger.lean) | 18 | The Granger representation theorem (p. 639) |
| [VAR](HAYCointegration/VAR.lean) | 18 | VAR, VECM, (10.2.13)–(10.2.28), (10.1.26), GRT for the VAR (pp. 632, 636–639) |
| [Examples](HAYCointegration/Examples.lean) | 12 | Examples 10.1–10.4 and the GRT instance (pp. 626–640) |
| [ReviewQuestions](HAYCointegration/ReviewQuestions.lean) | 12 | Review Questions 10.1.1–10.1.2, 10.2.1–10.2.4 (pp. 632–643) |
| [Johansen](HAYCointegration/Johansen.lean) | 4 | (10.2.33)–(10.2.38) (pp. 640–641) |
| [DOLS](HAYCointegration/DOLS.lean) | 8 | (10.4.3)–(10.4.15) (§10.4, pp. 652–656) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
