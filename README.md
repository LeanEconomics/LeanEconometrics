# Econometrics in Lean

Checked econometric theory, following Fumio Hayashi, *Econometrics* (Princeton University Press,
2000), and Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022). Each folder is an
independent Lean/Mathlib project for one chapter, with precise statements, a source map to the
book's results and pages, and reproducible proof checks. Shared probability and matrix
infrastructure that both books use lives under `Foundations/`, Hayashi under `Hayashi/`, and
Hansen under `Hansen/`. Where the books state the same result, it is proved once, in the more
general setting, and the other book's statement is a corollary that points to it.

The plan, scope and conventions are in [PROPOSAL-Econometrics.md](PROPOSAL-Econometrics.md).
Projects depend on Mathlib `v4.34.0` and, where they reuse probability or estimation results, on
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming) at a
pinned revision (see [PROVENANCE.md](PROVENANCE.md)).

## Foundations

| Project | Content | Checked results | Start here |
| --- | --- | --- | --- |
| [Foundations/MatrixAlgebra](Foundations/MatrixAlgebra/README.md) | F1 Matrix algebra: Hansen App. A, Hayashi App. A | 288 theorems: Hansen's Appendix A in full (partitioned inverses, Woodbury, determinants, eigenvalues, idempotents, Rayleigh–Ky Fan–Poincaré extrema, generalised eigenvalues, Cholesky/QR, norms, matrix calculus) and Hayashi's partitioned-matrix and Kronecker formulas reconstructed from their uses; the projection and annihilator of a data matrix with trace, rank and eigenvalue facts; the Moore–Penrose and generalised inverses with quadratic-form invariance; the Loewner order with inverse and determinant monotonicity and the efficient-weight sandwich inequality; `log det` gradient and the maximum of `log det A − tr(AB)`; twelve printed errors corrected with counterexamples (cofactor transpose, `log det` derivative, generalised eigenvalues real only for `B > 0`, Jordan form, Hansen p. 236 Moore–Penrose step) | [Project overview](Foundations/MatrixAlgebra/README.md) |
| [Foundations/Inequalities](Foundations/Inequalities/README.md) | F2 Inequalities: Hansen App. B | 162 theorems: all of Hansen's (B.1)–(B.52), from Jensen, Hölder, Minkowski and matrix Cauchy–Schwarz to the tools of the asymptotic chapters: Bernstein, the Rademacher law, symmetrisation, Khintchine and maximal Khintchine, Marcinkiewicz–Zygmund, Whittle for linear and quadratic forms, Rosenthal, von Bahr–Esseen, and the Kolmogorov and Billingsley maximal inequalities; printed errors in the Bernstein, Rosenthal and Whittle proofs corrected with counterexamples; explicit constants where the book's come from limit arguments | [Project overview](Foundations/Inequalities/README.md) |

## Hayashi

| Project | Chapter | Checked results | Start here |
| --- | --- | --- | --- |

## Hansen

| Project | Chapter | Checked results | Start here |
| --- | --- | --- | --- |

## Checking a project

From a project folder, with [elan](https://github.com/leanprover/elan) installed:

```bash
lake exe cache get
python scripts/verify.py
```

`verify.py` builds the library, freshly re-elaborates every contributed theorem, and checks that
each depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The same check runs
in CI for every project.

## License

Apache License 2.0; see [LICENSE](LICENSE). Nothing from either book is reproduced: statements are
the authors' results restated in Lean, cited by printed page and number.
