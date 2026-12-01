# Corrections and departures: Hayashi Chapter 3

Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), Chapter 3, pp. 186–257. Every
formula was read from the page images. Lean names are relative to `Hayashi.SingleEquationGMM`;
every book item is located in the [source map](source-map.md).

## Printed errors

1. **Analytical Exercise 10(e), p. 250 — ordering slip.** The book writes the limit of `δ̂ − δ`
   as `(σ_x² + a)⁻¹b` "where `(a, b)` is jointly normal with mean `0` and variance `S`". With
   `gᵢ = (xᵢεᵢ, xᵢvᵢ)'` and part (d)'s `a` the limit of `√n ḡ₂`, the vector that is `N(0, S)` is
   `(b, a)`, not `(a, b)`. Proved: `exercise_3_10_e` (the corrected statement, with
   `(b, a) ~ N(0, S)`); `exercise_3_10_e_printed` shows that if `(a, b)` were `N(0, S)` then `a`
   would have variance `s₁₁` while (d) forces `s₂₂`, a contradiction whenever `s₁₁ ≠ s₂₂`.
2. **Review Question 3.5.7, p. 216 — transpose.** "Premultiply both sides by `X`" should read
   `X'` (the displayed equation `X'y = X'Zδ + X'ε` is correct). Proved with `X'`: `review_3_5_7`.
3. **Proposition 3.9(a), p. 228 — missing hypothesis.** Consistency of 2SLS is asserted "under
   Assumptions 3.1–3.4", but 2SLS is `δ̂(S_xx⁻¹)` and the proof needs `S_xx →p Σ_xx` with `Σ_xx`
   finite and nonsingular, which Assumptions 3.1–3.4 do not give (under Assumptions 3.5 and 3.7
   it follows from (3.8.1): `homo3_sigmaXX_det`). `prop_3_9_a` assumes `E‖xᵢ‖² < ∞` and
   `det Σ_xx ≠ 0`.
4. **Proposition 3.6, p. 217 — `K = L`.** The limit `χ²(K − L)` is stated without excluding the
   just-identified case; then `J = 0` in every sample where `S_xz` is nonsingular
   (`galg_just_identified_J`, Review Question 3.4.2) and `χ²(0)` must be read as the point mass at
   `0`. `prop_3_6` and `review_3_6_1` are proved for `K > L`. Likewise Proposition 3.7 is proved
   for `K₁ < K` (`prop_3_7`).

## Departures (generalisations and conventions)

5. **Weighting matrices (Propositions 3.1, 3.3, 3.5, Review Questions 3.4.5, 3.5.2).** The book
   takes `W` positive definite (Definition 3.1) and then, in the review questions, singular `W`
   with `Σ_xz'WΣ_xz` nonsingular. All results are proved for `W` symmetric with `Σ_xz'WΣ_xz`
   nonsingular (`prop_3_1_a`–`prop_3_1_c`, `prop_3_3_a`–`prop_3_3_c`, `eq_3_5_11`), which covers
   both; positive definiteness plus Assumption 3.4 gives the nonsingularity (`gasy_QW_posDef`).
6. **Sampling error (3.4.11), p. 207.** `δ̂ − δ = M̂ḡ` holds only on samples where
   `S_xz'ŴS_xz` is nonsingular (`eq_3_4_11`). The form valid in every sample,
   `δ̂ − δ = M̂ḡ + (M̂S_xz − I)δ`, is used in the proofs (`galg_gmmEst_sub`, `eq_3_5_3`); the
   extra term is shown negligible even after multiplication by `√n` (`gasy_plim_remainder`).
7. **The GMM estimator is defined in every sample.** `gmmCoef A W b = (A'WA)⁻¹A'Wb` uses Lean's
   inverse, which is `0` for a singular matrix; the book's statements "with probability
   approaching one" become statements in which the estimator is a measurable function of the data
   (`gset_measurable_gmmEst`). Statements about a fixed sample assume the relevant nonsingularity
   (e.g. `σ̂² ≠ 0` in (3.8.3), `eq_3_8_3`).
8. **Nonlinear Wald statistic (Proposition 3.3(c)).** As in Chapter 2, the restriction is
   stated with a matrix function `A(·)` that equals the derivative of `a` at `δ` and is
   continuous at `δ` (`prop_3_3_c`, `gtest_wald_nl`); the book assumes continuous first
   derivatives, which implies this.
9. **Assumption 3.7.** `Assumption37` includes `σ² > 0`, which the book derives from the
   nonsingularity of `S` (Assumption 3.5); `homo3_sigmaXX_det` proves that derivation, and the
   integrability of `εᵢ²` is a consequence of the definition (`homo3_integral_sq`).
10. **Analytical Exercise 2.** The book treats `K = L = 1`; it is proved for any `K`, `L`
    (`exercise_3_2_a`–`exercise_3_2_d`, `gestS_entry`).
11. **Proposition 3.7 and Analytical Exercise 7.** The non-suspect instruments are `F'xᵢ` for any
    `K × K₁` matrix `F` of full column rank; the book's `F = [I_{K₁}; 0]` is a special case
    (`ginstF` in the instance).
12. **Sample indexing.** Observations are `i = 0, …, n − 1` (the book's `1, …, n`).

## Not formalised

13. **Proposition 3.8(a)–(b) for nonlinear restrictions** (p. 222): the book defers the proof to
    §7.4; it needs the constrained nonlinear GMM estimator, which no dependency provides. The
    linear case is proved (`prop_3_8_a_linear`, `prop_3_8_b_linear`, `prop_3_8_c`).
14. **The Hausman–Taylor statistic** (pp. 233–234): its `χ²(min(K − K₁, L − s))` limit, the
    numerical equality `H = C` when `K − K₁ ≤ L − s`, and the fact that `δ̄ − δ̂` lies in the range
    of `(Z'P₁Z)⁻¹ − (Z'PZ)⁻¹` are stated without proof (Hausman and Taylor, 1980; Newey, 1985).
    Proved: the finite-sample positive semidefiniteness (3.8.21) (`eq_3_8_21`), the invariance of
    the quadratic form to the generalized inverse for vectors in the range
    (`tsls_ginv_invariant`), and the GMM Hausman principle of Analytical Exercise 9.
15. **Discursive and empirical material**: the remarks on testing conditional homoskedasticity
    and serial correlation (p. 234), Review Question 3.9.1 (list the assumptions), the empirical
    application of §3.9 and its tables, and the empirical exercises.

## Organisation

16. The brief's file convention puts exercises in `Exercises.lean` and review questions in
    `ReviewQuestions.lean`. Here each analytical exercise and review question sits in the module
    that builds its machinery (for example Analytical Exercise 5 in `JTest`, Review Question 3.3.8
    in `Transform`); the names follow the book's numbering (`exercise_3_k_*`, `review_3_s_k*`) and
    the source map locates every one.
