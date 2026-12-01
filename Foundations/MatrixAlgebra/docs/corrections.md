# Corrections and departures: F1 Matrix Algebra

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Appendix A,
Matrix Algebra, pp. 958–978, and the matrix formulas of Fumio Hayashi, *Econometrics* (Princeton
University Press, 2000), Appendix A (not in our copy; reconstructed from its uses). Lean names are
relative to `Econometrics.MatrixAlgebra`. Every book item is located in the
[source map](source-map.md).

## Printed errors (false or misstated claims)

1. **Theorem A.1.12, p. 964 (cofactor formula).** The book: `A⁻¹ = (det A)⁻¹C` with `C = (Cᵢⱼ)` the
   matrix of cofactors. The inverse is `(det A)⁻¹C'`: the adjugate is the *transpose* of the
   cofactor matrix. Proved: `theorem_A_1_12`. Counterexample to the printed form:
   `A = [1 2; 3 4]` (`theorem_A_1_12_printed_false`).

2. **Theorem A.6.6, p. 974 (derivative of log det).** The statement writes `(A⁻)'` and the proof
   ends with `(det A)⁻¹C = A⁻¹ … by Theorem A.1.12`, inheriting error 1; the log also needs
   `det A > 0`. Proved: `∂ log det A/∂aᵢⱼ = (A⁻¹)ⱼᵢ`, i.e. `∂ log det A/∂A = (A⁻¹)'`, for
   `det A > 0` (`theorem_A_6_6`); for symmetric `A > 0` this is `A⁻¹` (`calc_logdet_posDef`).
   The proof's conclusion `∂ log det A/∂A = A⁻¹` is false for `A = [1 1; 0 1]`
   (`theorem_A_6_6_printed_false`).

3. **(A.5)–(A.6), p. 966.** "If `A` is idempotent then for any `c`, `c'Ac ≤ c'c` and
   `c'(I − A)c ≤ c'c`", proved via "`A` and `I − A` idempotent ⇒ positive semi-definite". Both need
   `A` symmetric. Proved for symmetric idempotent `A`: `eq_A_5`, `eq_A_6`. Counterexamples:
   `A = [1 5; 0 0]` (idempotent), `c = (1, 1)` gives `c'Ac = 6 > 2` (`eq_A_5_printed_false`);
   `c = (1, −1)` gives `c'(I − A)c = 6 > 2` (`eq_A_6_printed_false`).

4. **§A.14, p. 968 (reality of generalised eigenvalues).** "If `A` and `B` are real and symmetric
   then the generalised eigenvalues are real." False without `B` definite: `A = [0 1; 1 0]`,
   `B = diag(1, −1)` has `det(μB − A) = −(μ² + 1)`, root `μ = i`
   (`geneig_real_printed_false`). Proved for `B > 0`: `geneig_roots_real`. (The next sentence's
   `B^{−1/2}` also needs `B > 0`, which is the setting of `geneig_reduction`.)

5. **Theorem A.5 proof, p. 968.** The displayed chain
   `det(μB − AC⁻¹A') = (det B/det C) det(μC − A'B⁻¹A)` omits the factor `μ^{p−r}`. Proved:
   `μʳ det C · det(μB − AC⁻¹A') = μᵖ det B · det(μC − A'B⁻¹A)` (`theorem_A_5_det`).
   Counterexample to the printed identity: `p = 2`, `r = 1`, `B = I₂`, `C = 1`, `A = (1, 0)'`,
   `μ = 2` (sides `2` and `1`; `theorem_A_5_printed_false`). The theorem's conclusions are
   unaffected (`theorem_A_5`, `theorem_A_5_vec`). Two further slips in the same proof: "this
   implies (A.10) holds" should read "(A.9)", and the display `C(μ^{−1/2}C⁻¹A')μ = A'μ^{1/2}` drops
   `v` (it is `Cwμ = A'vμ^{1/2}`, as in `theorem_A_5_vec`).

6. **§A.13, p. 967 (Jordan form).** "`J = diag{J₁, …, J_r}` where `r` is the number of distinct
   eigenvalues … `Jᵢ` is `mᵢ × mᵢ` where `mᵢ` is the multiplicity." There is one Jordan block per
   independent eigenvector (geometric multiplicity), not one per distinct eigenvalue: `I₂` has the
   single eigenvalue `1` with multiplicity `2` but is not similar to `[1 1; 0 1]`
   (`decomp_jordan_printed_false`). Existence of the Jordan form is not formalised (see the source
   map).

7. **§A.15, p. 969 (generalised extrema).** "`max_{x'Bx=1} x'Ax = max_x x'Ax/x'x = μ₁`" (and the
   minimum): the denominator must be `x'Bx`. Proved: `geneig_rayleigh_max`, `geneig_rayleigh_min`.
   Counterexample to the printed chain: `k = 1`, `A = 1`, `B = 2` (`geneig_rayleigh_printed_false`).

8. **§A.15, p. 969 (determinant extrema with `I − A`).** "Suppose as well that `A > 0` … `max
   det(X'(I − A)X) = ∏(1 − λ_{k−i+1})` and `min = ∏(1 − λᵢ)`." These need `I − A ≥ 0` (the
   canonical-correlation setting where they are used); with only `A > 0` the factors `1 − λ` can be
   negative. Proved under `I − A ≥ 0`: `minmax_det_one_sub_max`, `minmax_det_one_sub_min`.
   Counterexample: `A = diag(3, 3, 1/2)`, `ℓ = 2`, where `X = [e₁ e₂]` gives `4` against the
   claimed maximum `−1` (`minmax_det_one_sub_printed_false`).

9. **§A.15, p. 970 (generalised determinant extrema with `I − A`).** With the constraint
   `X'BX = I`, the matrix must be `B − A`, not `I − A`: `X'(B − A)X = I − X'AX`. Proved:
   `max_{X'BX=I} det(X'(B − A)X) = ∏(1 − μ_{k−ℓ+j})`, `min = ∏(1 − μⱼ)` for `B − A ≥ 0`
   (`minmax_gen_det_one_sub`). Counterexample to the printed form: `k = ℓ = 1`, `B = 2`, `A = 1`,
   where the feasible value is `0` and the printed maximum `1 − μ₁ = 1/2`
   (`minmax_gen_det_one_sub_printed_false`).

10. **§A.18 (1), p. 972 (Gauss–Jordan).** "The Gauss–Jordan algorithm … obtains the solution for
    any pair (A.14) such that `A` is full rank." Step 1 divides by `aᵣᵣ`; without row interchanges
    (pivoting) this fails for nonsingular matrices with a zero leading entry, e.g. `[0 1; 1 0]`
    (`linsys_gauss_jordan_zero_pivot`). The mathematics the algorithm rests on (row operations
    preserve solutions, `[I | d]` gives `b = d`) is `linsys_row_ops`.

11. **§A.18 (2), p. 973 (misprint).** In the displayed triangular system the terms
    `r₁,ₖ₋₁bₖ₋₂`, `r₂,ₖ₋₁bₖ₋₂` and `rₖ₋₁,ₖ₋₁bₖ₋₂` should have `bₖ₋₁`. The correct row equations
    are `linsys_back_substitution`.

12. **Hansen §9.15, p. 236 (Hausman statistic; recorded here because F1 supplies the
    generalised-inverse facts).** "Let `A⁻` denote the Moore–Penrose generalised inverse … 
    `(V̂R̂(R̂'V̂R̂)⁻¹R̂'V̂)⁻ = R̂(R̂'V̂R̂)⁻¹R̂'`" is false for the Moore–Penrose inverse
    (`mp_hausman_printed_false`, `V = diag(1, 2)`, `R = (1, 1)'`). `R(R'VR)⁻¹R'` is a reflexive
    generalised inverse (`mp_hausman_reflexive`), and the Hausman quadratic form is the same for it
    as for the Moore–Penrose inverse because `x'A⁻x` does not depend on the choice of generalised
    inverse for `x` in the column space of symmetric `A` (`mp_quadForm_invariant`,
    `mp_hausman_quadForm`), so the statistic `H` is right.

## Misprints recorded only

13. §A.6, p. 961: "nonsingular if it is has full rank, e.g. `rank(A) = k`" (read "i.e.").
14. §A.9, §A.12: "decending" (twice); §A.9, §A.13: "diagaonal" (twice); §A.18: "This is is done"
    (twice); §A.15: "can be conveniently be written".

## Departures

15. **Symmetric means `IsHermitian`.** Real symmetric matrices are stated with Mathlib's
    `IsHermitian` (for real matrices, `A' = A`; `loewner_isHermitian_iff`).
16. **Ordered eigenvalues.** "`λ₁ ≥ ⋯ ≥ λₖ`" is Mathlib's `eigenvalues₀` (decreasing,
    `Fin (card k)`-indexed); `eigenVec` is the matching eigenvector. "The top `ℓ` eigenvalues" is a
    sum or product over `Finset.univ.filter (· < ℓ)`, the bottom `ℓ` over
    `Finset.univ.filter (k − ℓ ≤ ·)`.
17. **Eigenvalues of non-symmetric matrices (Theorem A.2).** They are the complex roots of the
    characteristic polynomial (with multiplicity): parts 1–3 are stated with
    `(A.map ofReal).charpoly.roots`, part 4 with root multiplicities over any field (so `AB` and `BA`
    may be rectangular products), part 5 as equality of characteristic polynomials.
18. **Rank-one updates (§A.6).** The Sherman–Morrison formula and (A.2) need `1 ± b'A⁻¹b ≠ 0`
    (equivalently `A ± bb'` nonsingular, `basic_det_add_smul_vecMulVec`); the hypothesis is stated.
    `(A + C)⁻¹ = A⁻¹(A⁻¹ + C⁻¹)⁻¹C⁻¹` holds for nonsingular `A`, `C` without assuming `A + C`
    nonsingular (`basic_inv_add`).
19. **Matrix calculus (§A.20).** Derivatives are entrywise, as in the book: `∂g/∂xⱼ` is the
    derivative at `0` of `t ↦ g(x + teⱼ)` and `∂g/∂aᵢⱼ` that of `t ↦ g(A + tEᵢⱼ)`.
20. **Theorem A.4.7.** Proved for every real symmetric `A` (the book states it for `A ≥ 0`): the
    Moore–Penrose inverse is `HΛ⁻H'` with `Λ⁻` inverting the nonzero eigenvalues.
21. **Cholesky.** Existence is proved for any `A > 0` indexed by a well-ordered finite type
    (`decomp_cholesky`, via Mathlib's LDL decomposition); uniqueness is proved for `k = 3` by the
    book's own algorithmic argument (`decomp_cholesky_three_unique`).
22. **The spectral norm** is defined as `λ_max(A'A)^{1/2}` for matrices with at least one column
    (and `0` otherwise); that it is the norm induced by the Euclidean norm is
    `norms_snorm_induced`.
23. **Hayashi Appendix A** is not in our copy. Its formulas are reconstructed from where Hayashi
    uses them (pp. 73, 79, 171, 174, 263, 267, 271, 278, 288–289, 309, 315, read from the page
    images) and named by content; the equation numbers `(A.k)` are Hayashi's citations, matched by
    content.
