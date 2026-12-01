# Source map: F1 Matrix Algebra

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Appendix A,
Matrix Algebra, pp. 958–978; and Fumio Hayashi, *Econometrics* (Princeton University Press, 2000),
Appendix A (partitioned matrices and Kronecker products), which is not in our copy and is
reconstructed from the places where Hayashi uses it (read from the page images). Lean names are
relative to `Econometrics.MatrixAlgebra`; modules are in `EMFMatrixAlgebra/`. Departures and
printed errors are in [corrections](corrections.md). Dependencies: Mathlib only.

## Hansen, Appendix A

### §A.1–A.4 Notation, complex matrices, addition, multiplication (pp. 958–961)

| Source | Claim | Lean |
| --- | --- | --- |
| §A.1 | vectors, matrices, transpose, symmetric, diagonal, triangular, identity, partitioned matrices | definitions: Mathlib `Matrix`, `transpose`, `IsSymm`/`IsHermitian`, `IsDiag`, `IsUpperTriangular`, `fromBlocks`; not restated |
| §A.2 | complex matrices, conjugate transpose | definitions: Mathlib `conjTranspose`; not restated (complexification `eigenC` in `Eigen`) |
| §A.3 | `A + B = B + A`, `A + (B + C) = (A + B) + C` | `basic_add_comm_assoc` |
| §A.4 | inner product `a'b = b'a`; orthogonal vectors | `basic_dotProduct_comm` |
| §A.4 | `(AB)ᵢⱼ` = row·column | `basic_mul_apply` |
| §A.4 | associativity, distributivity | `basic_mul_assoc_distrib` |
| §A.4 | partitioned product `[A₁₁ A₁₂; A₂₁ A₂₂][B…]` | `part_fromBlocks_mul` |
| §A.4 | `[A₁ ⋯ A_r][B₁; …; B_r] = ∑ AⱼBⱼ` | `part_fromCols_mul_fromRows`, `basic_mul_eq_sum_vecMulVec` |
| §A.4 | `AIᵣ = A`, `IₖA = A`; orthogonal and orthonormal matrices | `basic_mul_one_one_mul`; definitions (`H'H = I` in hypotheses) |

### §A.5 Trace (p. 961)

| Source | Claim | Lean |
| --- | --- | --- |
| §A.5 | `tr(cA) = c tr A`, `tr A' = tr A`, `tr(A + B)`, `tr Iₖ = k` | `basic_trace_rules` |
| (A.1) | `tr(AB) = tr(BA)` (rectangular) | `eq_A_1` |
| §A.5 | the derivation `tr(AB) = ∑ aᵢ'bᵢ` | `basic_trace_mul_eq_sum` |

### §A.6 Rank and inverse (pp. 961–962)

| Source | Claim | Lean |
| --- | --- | --- |
| §A.6 | rank; full rank; nonsingular ⇔ no `c ≠ 0` with `Ac = 0` | Mathlib `Matrix.rank`; `basic_det_ne_zero_iff`, `basic_rank_eq_card_iff` |
| §A.6 | the inverse exists and is unique | `basic_inverse_unique` |
| §A.6 | `(A⁻¹)' = (A')⁻¹`, `(AC)⁻¹ = C⁻¹A⁻¹` | `basic_inv_transpose_mul` |
| §A.6 | `(A + C)⁻¹ = A⁻¹(A⁻¹ + C⁻¹)⁻¹C⁻¹` | `basic_inv_add` |
| §A.6 | `A⁻¹ − (A + C)⁻¹ = A⁻¹(A⁻¹ + C⁻¹)⁻¹A⁻¹` | `basic_inv_sub_inv_add` |
| §A.6 | square orthonormal `H`: `H⁻¹ = H'`, `HH' = I`, `(H')⁻¹ = H` | `basic_orthonormal_square` |
| §A.6 | Woodbury identity | `basic_woodbury` (Mathlib `add_mul_mul_inv_eq_sub'`) |
| §A.6 | Sherman–Morrison | `basic_sherman_morrison`, via `basic_inv_add_smul_vecMulVec`, `basic_det_add_smul_vecMulVec` |
| (A.2) | `(A − bb')⁻¹ = A⁻¹ + (1 − b'A⁻¹b)⁻¹A⁻¹bb'A⁻¹` | `eq_A_2` |
| (A.3) | partitioned inverse (Hansen's mixed form) | `eq_A_3`; both Schur forms `part_inv_two_forms` (Mathlib `invOf_fromBlocks₁₁_eq`, `₂₂_eq`) |
| §A.6 | the four alternative expressions for `A¹¹, A²², A¹², A²¹` | `part_inv_alt_11`, `part_inv_alt_22`, `part_inv_alt_12`, `part_inv_alt_21` (with `part_push_12`, `part_push_21`) |
| §A.6 | Moore–Penrose inverse: the four equations; existence; uniqueness | `IsMoorePenrose`; `mp_pinv_isMoorePenrose` (`pinv`); `mp_unique`, `mp_eq_pinv` |
| §A.6 | example `[A₁₁ 0; 0 0]⁻ = [A₁₁⁻¹ 0; 0 0]` | `mp_block_example` |

### §A.7 Orthogonal and orthonormal matrices (p. 963)

| Source | Claim | Lean |
| --- | --- | --- |
| §A.7 | definitions (orthogonal, unit, orthonormal vectors and matrices) | definitions; not restated |
| §A.7 | square orthonormal `H`: full rank, `H'H = HH' = I`, `H⁻¹ = H'` | `basic_orthonormal_rank`, `basic_orthonormal_square` |

### §A.8 Determinant (pp. 963–964)

| Source | Claim | Lean |
| --- | --- | --- |
| §A.8 | Leibniz definition `det A = ∑_π ε_π a₁ⱼ₁ ⋯ aₖⱼₖ` | `determ_leibniz` |
| §A.8 | `2 × 2` determinant | `determ_two` |
| §A.8 | minors and cofactors | `determCofactor` (with `determ_cofactor_eq_adjugate`) |
| §A.8 | Laplace's expansion along any row | `determ_laplace` |
| Thm A.1.1–A.1.11 | determinant properties | `theorem_A_1_1` … `theorem_A_1_11` |
| Thm A.1.12 | `A⁻¹ = (det A)⁻¹C` — misprint | corrected `theorem_A_1_12` (`C'`); `theorem_A_1_12_printed_false` |

### §A.9 Eigenvalues (pp. 964–965)

| Source | Claim | Lean |
| --- | --- | --- |
| §A.9 | `det(λI − A) = 0` ⇔ `Ah = hλ` for some `h ≠ 0` | `eigen_det_eq_zero_iff` |
| §A.9 | normalised `h'h = 1` gives `λ = h'Ah`; `AH = HΛ` | `eigen_eigenVec_quad`; `eigen_mulVec_col`, `eigen_eigenVec_mulVec` |
| Thm A.2.1–A.2.3 | `det A = ∏λᵢ`, `tr A = ∑λᵢ`, nonsingular ⇔ all `λᵢ ≠ 0` | `theorem_A_2_1`, `theorem_A_2_2`, `theorem_A_2_3` |
| Thm A.2.4 | nonzero eigenvalues of `AB` and `BA` coincide | `theorem_A_2_4` (with multiplicity, rectangular, any field) |
| Thm A.2.5 | `A` and `B⁻¹AB` have the same eigenvalues | `theorem_A_2_5` |
| Thm A.2.6 | `(I − A)h = h(1 − λ)` | `theorem_A_2_6` |
| §A.9 | symmetric: eigenvalues real, `H` orthonormal, ordering `λ₁ ≥ ⋯ ≥ λₖ` | `eigen_roots_real`, `eigen_H_orthonormal`, `eigen_eigenvalues_eigenIdx`, `eigen_eigenVec_dotProduct` |
| Thm A.3 | spectral decomposition `A = HΛH'`, `H'H = I` | `theorem_A_3` (Mathlib `IsHermitian.spectral_theorem`) |
| §A.9 | `H'AH = Λ` | `eigen_HtAH` |
| §A.9 | symmetric invertible: `A⁻¹ = HΛ⁻¹H'` | `loewner_inv_spectral` |

### §A.10 Positive definite matrices (p. 965)

| Source | Claim | Lean |
| --- | --- | --- |
| §A.10 | definitions of `A ≥ 0`, `A > 0` | Mathlib `PosSemidef`, `PosDef` |
| Thm A.4.1–A.4.6 | properties of `A ≥ 0` | `theorem_A_4_1` … `theorem_A_4_6` |
| Thm A.4.7 | `A⁻ = HΛ⁻H'` | `theorem_A_4_7` (all symmetric `A`), `mp_symPinv_diag_rank` |

### §A.11 Idempotent matrices (pp. 965–966)

| Source | Claim | Lean |
| --- | --- | --- |
| §A.11 | `k = 1`: idempotent numbers are `0`, `1`; the example `[1/2 −1/2; −1/2 1/2]` | `idem_scalar`, `idem_example` |
| §A.11 | symmetric idempotent of rank `r`: `r` unit and `k − r` zero eigenvalues | `idem_eigenvalues`, `idem_rank_eq_trace` |
| (A.4) | `A = H diag(Iᵣ, 0) H'` | `eq_A_4` |
| §A.11 | `tr A = rank A`, `A ≥ 0` | `idem_rank_eq_trace`, `idem_posSemidef` |
| §A.11 | `A⁻ = A` | `mp_idempotent` |
| §A.11 | `I − A` idempotent | `idem_one_sub` |
| (A.5)–(A.6) | `c'Ac ≤ c'c`, `c'(I − A)c ≤ c'c` — need symmetry | corrected `eq_A_5`, `eq_A_6`; `eq_A_5_printed_false`, `eq_A_6_printed_false` |

### §A.12 Singular values (p. 966)

| Source | Claim | Lean |
| --- | --- | --- |
| §A.12 | `σⱼ = λⱼ(A'A)^{1/2}` real, nonnegative; number of nonzero = rank | `norms_singular_values` |
| §A.12 | nonzero singular values of `A` and `A'` agree | `norms_singular_values_transpose` |
| §A.12 | `A ≥ 0`: singular values = eigenvalues | `norms_singular_values_psd` |
| §A.12 | decreasing order convention | `eigenvalues₀` of `A'A` (convention) |

### §A.13 Matrix decompositions (p. 967)

| Source | Claim | Lean |
| --- | --- | --- |
| §A.13 | spectral decomposition | `theorem_A_3` |
| §A.13 | eigendecomposition with distinct eigenvalues | `decomp_eigendecomposition` |
| §A.13 | square root `A = BB'`, `B = HΛ^{1/2}H'` symmetric, `> 0` | `decomp_sqrt` (`psdSqrt`, `loewner_sqrt_mul_self`, `loewner_sqrt_posSemidef`) |
| §A.13 | singular value decomposition | not formalised: existence of the general SVD is not in Mathlib and no later project of the programme needs it (the symmetric uses go through the spectral decomposition); deferred, as is Eckart–Young, which rests on it |
| §A.13 | Cholesky | `decomp_cholesky` |
| §A.13 | QR | `decomp_qr` |
| §A.13, (A.7) | Jordan decomposition — misstated | `decomp_jordan_printed_false`; existence not formalised (not in Mathlib; not needed elsewhere) |

### §A.14 Generalised eigenvalues (pp. 967–968)

| Source | Claim | Lean |
| --- | --- | --- |
| §A.14 | `det(μB − A) = 0` ⇔ `Av = Bvμ` | `geneig_det_iff` |
| §A.14 | normalisation `v'Bv = 1` gives `μ = v'Av` | `geneig_normalised` |
| §A.14 | matrix form `AV = BVM` | `geneig_reduction` |
| §A.14 | symmetric `A`, `B` ⇒ real — needs `B > 0` | `geneig_roots_real`; `geneig_real_printed_false` |
| §A.14 | reduction to `B^{−1/2}AB^{−1/2}`, `V = B^{−1/2}H`, `V'BV = I` | `genC`, `genEig`, `genVecMat`, `geneig_reduction`, `geneig_det_factor`, `geneig_det_eq_zero_iff` |
| §A.14 | `(B − A)v = Bv(1 − μ)` | `geneig_one_sub` |
| Thm A.5, (A.8)–(A.9) | same nonzero generalised eigenvalues | `theorem_A_5` (via the corrected identity `theorem_A_5_det`; `theorem_A_5_printed_false`) |
| Thm A.5, (A.10)–(A.12) | `w = μ^{−1/2}C⁻¹A'v` solves (A.12), `w'Cw = 1` | `theorem_A_5_vec` |

### §A.15 Extrema of quadratic forms (pp. 969–970)

| Source | Claim | Lean |
| --- | --- | --- |
| bullet 1 | `max_{x'x=1} x'Ax = max x'Ax/x'x = λ₁`, at `h₁` | `extrema_rayleigh_max` |
| bullet 2 | `min = λₖ`, at `hₖ` | `extrema_rayleigh_min` |
| bullet 3 | Ky Fan `max_{X'X=I} tr(X'AX) = ∑_{i≤ℓ} λᵢ` (and the `(X'X)⁻¹` form) | `extrema_kyFan_max`, `extrema_kyFan_ratio` |
| bullet 4 | `min = ∑ λ_{k−i+1}` | `extrema_kyFan_min`, `extrema_kyFan_ratio` |
| (M–N 11.13) | the proof | self-contained: `extrema_trace_weights`, `extrema_weighted_sum_le`, `extrema_weighted_sum_ge` |
| bullet 5 | `max det(X'AX) = ∏_{i≤ℓ} λᵢ` (`A > 0`) | `minmax_det_max` |
| bullet 6 | `min det(X'AX) = ∏ λ_{k−i+1}` | `minmax_det_min` |
| bullets 7–8 | `max/min det(X'(I − A)X)` — need `I − A ≥ 0` | `minmax_det_one_sub_max`, `minmax_det_one_sub_min`; `minmax_det_one_sub_printed_false` |
| (M–N 11.15) | the proof: Poincaré separation (Courant–Fischer) | `minmax_poincare` (with `minmax_exists_kernel`, `minmax_quad_le`, `minmax_quad_ge`) |
| p. 969 | generalised `max/min x'Ax` over `x'Bx = 1` — denominator `x'Bx` | `geneig_rayleigh_max`, `geneig_rayleigh_min`; `geneig_rayleigh_printed_false` |
| p. 970 | generalised trace extrema | `geneig_kyFan_max`, `minmax_gen_kyFan_min` |
| p. 970 | generalised determinant extrema (`A > 0`) | `minmax_gen_det` (via `minmax_gen_transfer`) |
| p. 970 | generalised `I − A` bullets — must be `B − A` | `minmax_gen_det_one_sub`; `minmax_gen_det_one_sub_printed_false` |
| p. 970 | change of variables `X ↦ CX` | `geneig_change_vars_det` (and `geneig_change_vars`) |

### §A.16 Cholesky decomposition (pp. 970–971)

| Source | Claim | Lean |
| --- | --- | --- |
| §A.16 | `A = LL'`, `L` lower triangular, positive diagonal | `decomp_cholesky` (from Mathlib `LDL.lower_conj_diag`) |
| §A.16 | uniqueness | `decomp_cholesky_three_unique` (the book's `k = 3` argument) |
| §A.16 | triangular determinant = product of diagonal | `theorem_A_1_10` |
| §A.16 | the `3 × 3` formulas | `decomp_cholesky_three` |
| §A.16 | `chol` in MATLAB/R | not formalised (software) |

### §A.17 QR decomposition (pp. 971–972)

| Source | Claim | Lean |
| --- | --- | --- |
| §A.17 | existence via Cholesky: `Q = A(L')⁻¹`, `R = L'`, `Q'Q = I` | `decomp_qr` |
| §A.17 | Gram–Schmidt, Householder; numerical stability | not formalised (numerical algorithms) |

### §A.18 Solving linear systems (pp. 972–973)

| Source | Claim | Lean |
| --- | --- | --- |
| (A.13) | unique solution `b = A⁻¹c` | `linsys_unique` |
| (A.14)–(A.15) | row operations preserve the solution; `[I | d]` gives `b = d` | `linsys_row_ops` |
| §A.18 (1) | Gauss–Jordan for every full-rank `A` — needs pivoting | `linsys_gauss_jordan_zero_pivot` |
| §A.18 (2) | QR: `Rb = Q'c`; back substitution (index misprint) | `linsys_qr`, `linsys_back_substitution` |
| §A.18 (3) | Cholesky: forward then back substitution | `linsys_cholesky`, `linsys_forward_substitution`, `linsys_back_substitution` |
| §A.18 | which algorithm to use | not formalised (numerical advice) |

### §A.19 Algorithmic matrix inversion (p. 974)

| Source | Claim | Lean |
| --- | --- | --- |
| §A.19 1–3 | inversion by Gauss–Jordan, QR (`RB = Q'`), Cholesky (`LC = I`, `L'B = C`) | `linsys_inverse_methods` |

### §A.20 Matrix calculus (pp. 974–975)

| Source | Claim | Lean |
| --- | --- | --- |
| §A.20 | vector derivative (entrywise) | convention of `theorem_A_6_1` … (see corrections, departure 19) |
| Thm A.6.1 | `∂(a'x)/∂x = ∂(x'a)/∂x = a` | `theorem_A_6_1` |
| Thm A.6.2 | `∂(x'A)/∂x = A`, `∂(Ax)/∂x' = A` | `theorem_A_6_2` |
| Thm A.6.3 | `∂(x'Ax)/∂x = (A + A')x` | `theorem_A_6_3` |
| Thm A.6.4 | `∂²(x'Ax)/∂x∂x' = A + A'` | `theorem_A_6_4` |
| Thm A.6.5 | `∂tr(BA)/∂A = B'` | `theorem_A_6_5` |
| Thm A.6.6 | `∂ log det A/∂A` — misstated | corrected `theorem_A_6_6` (`(A⁻¹)'`, `det A > 0`), `calc_logdet_posDef`; `theorem_A_6_6_printed_false`; the cofactor step `calc_det_add_single` |

### §A.21 Kronecker products and the vec operator (pp. 975–976)

| Source | Claim | Lean |
| --- | --- | --- |
| §A.21 | definitions of `vec` and `A ⊗ B` | `kron_defs` (Mathlib `Matrix.vec`, `kroneckerMap`) |
| Thm A.7.1–A.7.10 | Kronecker properties | `theorem_A_7_1` … `theorem_A_7_10` |

### §A.22 Vector norms (pp. 976–977)

| Source | Claim | Lean |
| --- | --- | --- |
| §A.22 | norm axioms for the Euclidean norm | `norms_vnorm_norm_axioms` (`vnorm`, `norms_vnorm_eq`, `norms_vnorm_sq`) |
| §A.22 | seminorm, `p`-norm, 1-norm, sup-norm definitions | definitions (stated in `norms_scalar_case`) |
| §A.22 | `m = 1`: all coincide with `|a|` | `norms_scalar_case` |

### §A.23 Matrix norms (pp. 977–978)

| Source | Claim | Lean |
| --- | --- | --- |
| §A.23 | `‖A‖_F = ‖vec A‖ = (tr A'A)^{1/2} = (∑aᵢⱼ²)^{1/2}` | `fnorm`, `norms_fnorm_eq`, `norms_vec_dot` |
| (A.16) | symmetric `A`: `‖A‖_F = (∑λ²)^{1/2}` | `eq_A_16` |
| (A.17) | `‖ab'‖_F = ‖a‖‖b‖`, `‖aa'‖_F = ‖a‖²` | `eq_A_17`, `norms_fnorm_vecMulVec` |
| §A.23 | spectral norm `‖A‖ = λ_max(A'A)^{1/2}` | `snorm`, `norms_snorm_def`, `norms_snorm_induced` |
| §A.23 | `λ_max(A'A) = ‖A'A‖`, symmetric `A`: `‖A‖ = max|λⱼ|` | `norms_snorm_symmetric` |
| §A.23 | rank one: `‖ab'‖ = ‖a‖‖b‖ = ‖ab'‖_F` | `norms_snorm_vecMulVec` |
| (A.18) | `‖A‖ ≤ ‖A‖_F` | `eq_A_18` |
| (A.19) | `‖A‖_F ≤ √r ‖A‖` | `eq_A_19` |
| §A.23 | induced norm: triangle inequality, consistency, sub-multiplicativity | `norms_snorm_add_le`, `norms_snorm_consistent`, `norms_snorm_mul_le` |
| §A.23 | the spectral norm is induced by the Euclidean norm | `norms_snorm_induced` |

Appendix A has no exercises.

## Hayashi, Appendix A (reconstructed by content)

| Source | Claim | Lean |
| --- | --- | --- |
| Hayashi (A.4), as used on p. 263 | partitioned product; partitioned matrix × stacked vector; block-diagonal × stacked vector ((4.1.8)) | `part_block_mul`, `part_mulVec_block`, `part_blockDiagonal_mulVec` (`partBlock`, `partVec`, `part_block_blockDiagonal_self`, `part_block_blockDiagonal_ne`) |
| Hayashi (A.4), (A.5), (A.9), as used on p. 79 | block-diagonal products, transposes, inverses (Chow test) | `part_blockDiagonal_mul`, `part_blockDiagonal_inv` |
| Hayashi (A.5), (A.9), as used on p. 271 | `S'xzŴSxz` and `(S'xzŴSxz)⁻¹S'xzŴ` block diagonal | `part_blockDiagonal_mul`, `part_blockDiagonal_inv` |
| Hayashi (A.6)–(A.7), as used on pp. 267, 278, 315 | `(m, h)` block of `diag(Aₘ) W diag(Bₕ)` is `AₘWₘₕBₕ` | `part_block_diag_mul_diag` |
| Hayashi (A.8), as used on pp. 288–289 | `[A₁' ⋯ A_M'] W [B₁; …; B_M] = ∑ₘ∑ₕ Aₘ'WₘₕBₕ` | `part_stacked_transpose_mul` |
| Hayashi (A.10), as used on p. 73 | lower-right block of `(X'X)⁻¹` is `(X₂'M₁X₂)⁻¹` | `idem_fwl_inv_block` |
| Hayashi (A.10), as used on p. 171 | `E(xx')⁻¹` for `x = (1, x̃')'` | `part_bordered_inv` |
| Hayashi (A.10), as used on p. 174 | `B̂²² = [E'E/n − (E'X/n)Sxx⁻¹(X'E/n)]⁻¹` | `part_inv_block_22` |
| Hayashi, p. 171 (∗) | `(X'X)⁻¹(X'VX)(X'X)⁻¹ ≥ (X'V⁻¹X)⁻¹` | `loewner_ols_gls` (from `loewner_sandwich`) |
| Hayashi (4.5.11), p. 278 | `(m, h)` block of `Σ ⊗ B` is `σₘₕB` | `kron_block` |
| Hayashi (A.8), as used on pp. 289, 309 (with `S = Σ ⊗ E(xx')`) | block sums with Kronecker weights | `part_stacked_transpose_mul`, `kron_block` |
| Hayashi (A.11), (A.13)–(A.15), as used on p. 309 | Kronecker transpose, mixed product, inverse; `(I ⊗ X)'y` blocks; `(I ⊗ X)'(A ⊗ B)(I ⊗ X) = A ⊗ X'BX` | `theorem_A_7_4`, `theorem_A_7_2`, `theorem_A_7_7`, `kron_one_transpose_mulVec`, `kron_sandwich` |
| Hayashi, p. 309, Exercise 4.2(c) (matrix identity) | SUR with identical regressors is OLS | `kron_gls_identical_regressors` |
| Hayashi Ch 4 | `Σ ⊗ Iₙ` versus `Iₙ ⊗ Σ` | `kron_comm` |
| Hayashi Ch 4 | `vec(AB) = (I ⊗ A)vec B` | `kron_one_mulVec_vec` |

## New infrastructure for the programme (proposal §2.1, F1)

| Item | Lean |
| --- | --- |
| projection `P = X(X'X)⁻¹X'`, annihilator `M = I − P` | `projMat`, `annMat`; `idem_gram_det_ne_zero_iff` (full column rank) |
| symmetric, idempotent, `PX = X`, `MX = 0`, `X'M = 0`, `PM = MP = 0` | `idem_projMat_transpose`, `idem_projMat_isHermitian`, `idem_projMat_idempotent`, `idem_annMat_transpose`, `idem_annMat_isHermitian`, `idem_annMat_idempotent`, `idem_projMat_mul_self`, `idem_annMat_mul_self`, `idem_transpose_mul_annMat`, `idem_projMat_mul_annMat` |
| `tr P = k`, `tr M = n − k`, `rank P = k`, `rank M = n − k` | `idem_trace_projMat`, `idem_trace_annMat`, `idem_rank_projMat`, `idem_rank_annMat` |
| rank = trace for symmetric idempotents; eigenvalues in `{0, 1}`; `P, M ≥ 0` | `idem_rank_eq_trace`, `idem_projMat_annMat_eigenvalues`, `idem_projMat_annMat_posSemidef` |
| fitted values, normal equations, `y'y = y'Py + y'My`, column spaces, reparametrisation | `idem_fitted_residual`, `idem_sum_of_squares`, `idem_projMat_mulVec_eq_self_iff`, `idem_annMat_mulVec_eq_self_iff`, `idem_projMat_mul_right` |
| Moore–Penrose: definition, existence (spectral), uniqueness; generalised inverses; `x'A⁻x` invariance | `IsMoorePenrose`, `pinv`, `symPinv`, `mp_pinv_isMoorePenrose`, `mp_unique`, `IsGenInverse`, `mp_quadForm_invariant`, `mp_quadForm_invariant_general`, `mp_of_det_ne_zero`, `mp_vecMulVec` |
| Hansen p. 236 Hausman step | `mp_hausman_reflexive`, `mp_hausman_quadForm`, `mp_hausman_printed_false` |
| Loewner order: `A ≥ B > 0 ⇔ B⁻¹ ≥ A⁻¹`; congruence; det and trace monotone | `loewner_inv_antitone`, `loewner_inv_le_iff`, `loewner_congr`, `loewner_det_mono`, `loewner_trace_mono`, `loewner_le_iff`, `loewner_posDef_add` |
| efficient-weight sandwich `(G'WG)⁻¹G'WΩWG(G'WG)⁻¹ ≥ (G'Ω⁻¹G)⁻¹` | `loewner_sandwich` |
| Rayleigh, Ky Fan, Courant–Fischer/Poincaré | `extrema_*`, `minmax_poincare` |
| generalised eigenvalue problem for `B > 0` | `GenEigen` module, `minmax_gen_*` |
| Eckart–Young | not formalised: rests on the SVD (deferred above) |
| derivatives of `x'Ax`, `tr(AB)`, `log det A` (gradient `(A⁻¹)'`, `A⁻¹` for `A > 0`) | `theorem_A_6_3`, `theorem_A_6_5`, `theorem_A_6_6`, `calc_logdet_posDef` |
| `max_{A>0} log det A − tr(AB) = −log det B − k` at `A = B⁻¹` | `calc_logdet_trace_max` (with `calc_logdet_sub_trace_le`) |

Deferred under proposal decision 6: none of the decision-6 items occurs in this project.
