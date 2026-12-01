# Corrections and departures: Hayashi Chapter 4

Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), Chapter 4, pp. 258–322. Every
formula was read from the page images. Lean names are relative to
`Hayashi.MultipleEquationGMM`; every book item is located in the [source map](source-map.md).

## Printed errors

1. **Review Question 4.7.4, p. 307 — hint.** The hint says "Note that `y₁ + y₂ + y₃ = 0`". The
   dependent variables are the cost shares, which add up to one, so `y₁ + y₂ + y₃ = 1` (the
   vector of ones `1ₙ`, which is a column of `X`). Proved: `review_4_7_4`, for any
   `y₁ + y₂ + y₃` in the column space of `X` (in particular `1ₙ`): the equation-by-equation OLS
   coefficients sum to `c` (the adding-up restrictions when `1ₙ = Xc`) and the residual
   covariance matrix is singular. With the printed `= 0` the coefficient sums would be `0`, not
   the adding-up values.
2. **Review Question 4.7.2, p. 307 — hint.** The hint requires the homogeneity identity "for any
   scalar `λ ≠ 0`", but `log(λ·pⱼ)` is undefined for `λ < 0`. Proved for `λ > 0`, written with
   `c = log λ` ranging over all of `ℝ`: `review_4_7_2`, `translog_shift`.
3. **Monotonicity, p. 300.** The text says the fitted cost function's monotonicity (positive
   cost shares) is violated for some prices "for any values of the coefficients". This is false:
   for the Cobb–Douglas case (`γⱼₖ = 0`, `γⱼQ = 0`) with `αⱼ ≥ 0` every share is nonnegative at
   all prices and outputs (`factor_monotonicity_cobbDouglas`). What is true, and proved, is that
   the `j`-th share becomes negative at some prices and output as soon as its equation has a
   nonzero slope (`γⱼₖ ≠ 0` for some `k`, or `γⱼQ ≠ 0`) (`factor_monotonicity_violated`).

## Departures (hypotheses made explicit)

4. **Assumption 4.7 (p. 274).** `E(εᵢₘεᵢₕ | xᵢₘ, xᵢₕ) = σₘₕ` presupposes that `εᵢₘεᵢₕ` is
   integrable; `Assumption47` states it.
5. **(4.5.9), p. 277 — nonsingularity.** "`Σ` and `E(xᵢxᵢ')` are nonsingular" needs at least one
   equation and one instrument (`[Nonempty ι]`, `[Nonempty k]`): with no instruments `S` is the
   empty matrix and says nothing about `Σ`. `tsls_nonsingular` and the propositions that use it
   carry these hypotheses.
6. **Estimators in data form.** 3SLS, SUR, random effects and pooled OLS are defined as GMM
   estimators (`tslsEst`, `surEst`, `reEst`, `pooledGMM`); the book's closed forms (4.5.12),
   (4.6.8), (4.6.11) and the data-matrix forms of Analytical Exercises 1–2 are proved on samples
   where `Σ̂`, `S_xx` (`X'X`) and the relevant normal-equation matrices are nonsingular. Lean's
   inverse of a singular matrix is `0`; Proposition 4.3(b) is proved with the singular-sample
   events handled explicitly (`me_prob_block_singular`).
7. **Footnote 12, p. 299.** The equivalence "`Γ + ss' − S` negative semidefinite for every share
   vector `s` iff `Γ` negative semidefinite" is proved without the symmetry (4.7.2) and for any
   number of inputs (`footnote_12`, `footnote_12_eta`).
8. **`J` and `C` tests.** As in Chapter 3, the limits `χ²(K − L)` are proved for
   over-identified models (`Σₘ Kₘ > Σₘ Lₘ`, and `K > L` for the common-coefficient tests): with
   exact identification `J = 0` (`review_4_5_10`).
9. **p. 275, "`E(xᵢₘxᵢₕ')` exists".** The book infers finiteness of `E(xᵢₘxᵢₕ')` from that of `S`
   under Assumption 4.7; this is proved (`homo_x_memLp`, `homo_xx_integrable`) from
   `σₘₘ > 0` (`homo_sigma_pos`) and the integrability of `εᵢₘ²xᵢₘₖ²`, rather than assumed.
10. **Proposition 4.4 and Review Questions 4.5.2, 4.5.8(a).** Footnote 3's finiteness of
    `E(zᵢₘzᵢₕ')` is a hypothesis (`MemLp (z m 0) 2`). Without Assumption 4.7, Review Questions
    4.5.2 and 4.5.8(a) take a consistent measurable first step and the nonsingularity of the
    limit `[σₘₕE(xᵢₘxᵢₕ')]` and of `Σ_xz'WΣ_xz` as hypotheses (`review_4_5_2`, `review_4_5_8_a`);
    under Assumption 4.7 these are theorems.
11. **SUR assumption (4.5.18).** "`xᵢ` is the union of the `zᵢₘ`" is encoded as `zᵢₘ = Dₘ'xᵢ` for
    selection (or any) matrices `Dₘ` (`surZ`); every SUR result holds for this more general
    form. Review Question 4.5.6 is the statement that SUR depends on `xᵢ` only through the
    `zᵢₘ = Dₘ'xᵢ` (`review_4_5_6`).

## Departures ("not necessarily" answers)

12. **Counterexamples.** The book's "No" or "Not necessarily" answers are proved by explicit
    counterexamples at the level of the population moments (or of the data), which is what
    the book's reasoning uses: Review Question 4.5.1 (a law with `E(xε) = 0` but
    `E(ε²x²) ≠ E(ε²)E(x²)`, `review_4_5_1_a'`), 4.5.9 (a nonzero bias of SUR when a cross
    orthogonality fails, `review_4_5_9_c`, through `lgmm_bias`), 4.6.2 (a nonzero limit of the
    random-effects sampling error, `review_4_6_2_b`), 4.6.3 (data for which efficient GMM,
    pooled OLS and random effects differ, `review_4_6_3`), Analytical Exercise 7(b) (a positive
    definite non-Kronecker weight for which multiple-equation GMM is not equation-by-equation
    2SLS, `exercise_4_7_b`) and 9(d) (`exercise_4_9_d_a`). They do not construct complete data
    generating processes satisfying every remaining assumption.
13. **Analytical Exercise 9.** The book's moment matrices carry factors `1/n`, which cancel in
    `a` and `b`; `exercise_4_9_c` states the sums without them. Part (d)'s limits are stated for
    any sequences with the stated limits (`exercise_4_9_d_b`).
14. **Analytical Exercise 3.** Part (b) is not formalised (see the source map: the needed
    conditional-expectation lemma for independent σ-fields is absent from Mathlib). Parts (c) and
    (d) are proved for fixed `Z` with Chapter 1's error moments `E(ε) = 0`,
    `Var(ε) = Σ ⊗ Iₙ`, which is what (b) delivers conditionally on `Z`.
15. **Analytical Exercise 4(d).** The algebraic comparison is proved for any positive definite
    `Ŝ` with `Ŵₘₘ = Ŝₘₘ⁻¹` and full-column-rank blocks `S_xz,m` (`exercise_4_4_d`); positive
    definiteness of `Ŝ` is the condition under which Proposition 3.5's algebra applies.
16. **Analytical Exercise 2(f).** The reordering of the rows is a reindexing equivalence
    (`exReorder`), and the claim is proved as the invariance of the quadratic forms
    `Z'(Σ̂ ⊗ Iₙ)Z = Z̃'(Iₙ ⊗ Σ̂)Z̃` and `Z'(Σ̂ ⊗ Iₙ)y = Z̃'(Iₙ ⊗ Σ̂)ỹ` (`exercise_4_2_f`), from
    which the reordered RE and pooled-OLS formulas follow.
