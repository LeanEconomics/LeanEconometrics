# F1 Matrix Algebra, in Lean

This is the `Foundations/MatrixAlgebra` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It is the
shared matrix-algebra layer for the formalisations of Bruce E. Hansen, *Econometrics* (Princeton
University Press, 2022; cited by the manuscript's pages) and Fumio Hayashi, *Econometrics*
(Princeton University Press, 2000). Run the commands below from this directory.
[Return to the library index](../../README.md).

It covers Hansen's Appendix A (Matrix Algebra, pp. 958–978) in full — every numbered theorem and
displayed claim — and the content of Hayashi's Appendix A (partitioned matrices and Kronecker
products), which is missing from our copy and is reconstructed from the places where Hayashi uses
it. It also builds the matrix infrastructure the later chapters of both books need: the
projection and annihilator of a data matrix, the Moore–Penrose and generalised inverses, the
Loewner order, Rayleigh–Ky Fan–Poincaré extremal eigenvalue theory, generalised eigenvalue
problems, and the log-determinant calculus of Gaussian likelihoods. Twelve printed errors are
corrected, with Lean counterexamples to the cofactor formula of Theorem A.1.12, the derivative of
`log det` in Theorem A.6.6, (A.5)–(A.6) for non-symmetric idempotents, the reality of generalised
eigenvalues, the determinant identity in the proof of Theorem A.5, the Jordan form, the
generalised Rayleigh quotient, the `I − A` determinant extrema (ordinary and generalised), the
Gauss–Jordan claim, and Hansen's p. 236 Moore–Penrose step, as recorded in
[corrections](docs/corrections.md). The existence of the general singular value decomposition and
of the Jordan form, and Eckart–Young, are not formalised (see the
[source map](docs/source-map.md)). The project depends on Mathlib only. The library contains
**288 theorems**.

* **Basics and partitioned matrices** (§§A.3–A.7, (A.1)–(A.3)): trace rules and
  `tr(AB) = tr(BA)` (`eq_A_1`), inverse identities, Woodbury, Sherman–Morrison and (A.2)
  (`basic_woodbury`, `basic_sherman_morrison`, `eq_A_2`), the partitioned inverse in Hansen's
  form and its four alternative blocks (`eq_A_3`, `part_inv_alt_11` …), orthonormal matrices.
* **Hayashi's Appendix A** by content: `M × M` partitioned and block-diagonal products, transposes
  and inverses (`part_block_mul`, `part_blockDiagonal_mul`, `part_blockDiagonal_inv`), the
  `(m, h)` blocks of `diag(Aₘ)W diag(Bₕ)` (`part_block_diag_mul_diag`), stacked quadratic forms
  (`part_stacked_transpose_mul`), the bordered and Frisch–Waugh inverses (`part_bordered_inv`,
  `idem_fwl_inv_block`), and the Kronecker identities of Chapter 4 (`kron_sandwich`,
  `kron_gls_identical_regressors`, `kron_comm`).
* **Determinants** (§A.8, Theorem A.1): Leibniz, Laplace, and parts 1–12, with the cofactor
  formula corrected (`theorem_A_1_12`).
* **Eigenvalues and positive definite matrices** (§§A.9–A.10, A.12; Theorems A.2–A.4): the
  spectral decomposition and an ordered-eigenvector API (`theorem_A_3`, `eigenVec`), singular
  values (`norms_singular_values_psd`), the Moore–Penrose inverse `HΛ⁻H'` (`theorem_A_4_7`).
* **Idempotents, projections and annihilators** (§A.11): eigenvalues in `{0, 1}`,
  `rank = trace` (`idem_rank_eq_trace`), corrected (A.5)–(A.6) (`eq_A_5`, `eq_A_6`), and the
  `P = X(X'X)⁻¹X'`, `M = I − P` API (`projMat`, `annMat`, `idem_trace_annMat`, …).
* **Moore–Penrose and generalised inverses**: definition, existence and uniqueness
  (`mp_pinv_isMoorePenrose`, `mp_unique`), `x'A⁻x` invariance (`mp_quadForm_invariant`) and the
  Hausman step (`mp_hausman_quadForm`).
* **The Loewner order**: `A ≥ B > 0 ⇔ B⁻¹ ≥ A⁻¹` (`loewner_inv_le_iff`), determinant
  monotonicity (`loewner_det_mono`), the efficient-weight sandwich (`loewner_sandwich`), the
  square root (`psdSqrt`).
* **Extrema of quadratic forms** (§A.15): Rayleigh (`extrema_rayleigh_max`), Ky Fan
  (`extrema_kyFan_max`, `extrema_kyFan_min`), Poincaré separation (`minmax_poincare`), the
  determinant extrema (`minmax_det_max`, `minmax_det_one_sub_max`, …) and their generalised
  versions.
* **Generalised eigenvalues** (§A.14, Theorem A.5): reduction to `B^{-1/2}AB^{-1/2}`
  (`geneig_reduction`), reality for `B > 0` (`geneig_roots_real`), Johansen's duality
  (`theorem_A_5`, `theorem_A_5_vec`).
* **Decompositions and linear systems** (§§A.13, A.16–A.19): eigendecomposition, Cholesky (general
  and the `3 × 3` formulas), QR, triangular substitution, inversion methods.
* **Matrix calculus** (§A.20, Theorem A.6): gradients of `a'x`, `x'Ax`, `tr(BA)`, `log det A`, and
  `max_{A>0} log det A − tr(AB)` at `A = B⁻¹` (`calc_logdet_trace_max`).
* **Kronecker products and norms** (§§A.21–A.23, Theorem A.7): Theorem A.7 parts 1–10; Euclidean,
  Frobenius and spectral norms, (A.16)–(A.19), the induced-norm identities.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basic](EMFMatrixAlgebra/Basic.lean) | 22 | Addition, multiplication, trace, (A.1), inverses, Woodbury, Sherman–Morrison, (A.2), orthonormal matrices (Hansen §§A.3–A.7, pp. 960–963) |
| [Partitioned](EMFMatrixAlgebra/Partitioned.lean) | 21 | (A.3) and the alternative blocks; Hayashi (A.4)–(A.10) partitioned and block-diagonal formulas |
| [Determinant](EMFMatrixAlgebra/Determinant.lean) | 17 | Leibniz, cofactors, Laplace, Theorem A.1 (Hansen §A.8, pp. 963–964) |
| [Eigen](EMFMatrixAlgebra/Eigen.lean) | 19 | Theorem A.2, Theorem A.3, the ordered eigen API (Hansen §A.9, pp. 964–965) |
| [Idempotent](EMFMatrixAlgebra/Idempotent.lean) | 34 | §A.11, (A.4)–(A.6), projection and annihilator API, Frisch–Waugh block (Hansen pp. 965–966) |
| [MoorePenrose](EMFMatrixAlgebra/MoorePenrose.lean) | 20 | Moore–Penrose and generalised inverses, Theorem A.4.7, the p. 236 Hausman step |
| [Loewner](EMFMatrixAlgebra/Loewner.lean) | 23 | Theorem A.4.1–A.4.6, square root, Loewner order, sandwich lemma (Hansen §§A.10, A.13) |
| [Rayleigh](EMFMatrixAlgebra/Rayleigh.lean) | 19 | Rayleigh quotients and Ky Fan (Hansen §A.15, p. 969) |
| [GenEigen](EMFMatrixAlgebra/GenEigen.lean) | 20 | Generalised eigenvalues, Theorem A.5, generalised Rayleigh and Ky Fan (Hansen §§A.14–A.15) |
| [MinMax](EMFMatrixAlgebra/MinMax.lean) | 25 | Poincaré separation, determinant extrema and their generalised forms (Hansen §A.15, pp. 969–970) |
| [Norms](EMFMatrixAlgebra/Norms.lean) | 24 | Vector and matrix norms, (A.16)–(A.19), singular values (Hansen §§A.12, A.22–A.23) |
| [Decompositions](EMFMatrixAlgebra/Decompositions.lean) | 7 | Eigendecomposition, square root, Cholesky, QR, Jordan correction (Hansen §§A.13, A.16–A.17) |
| [LinearSystems](EMFMatrixAlgebra/LinearSystems.lean) | 8 | (A.13)–(A.15), substitution, QR and Cholesky solution, inversion (Hansen §§A.18–A.19) |
| [Calculus](EMFMatrixAlgebra/Calculus.lean) | 12 | Theorem A.6, log-determinant gradient and maximisation (Hansen §A.20, pp. 974–975) |
| [Kronecker](EMFMatrixAlgebra/Kronecker.lean) | 17 | `vec`, Theorem A.7, Hayashi's Chapter 4 Kronecker identities (Hansen §A.21, pp. 975–976) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
