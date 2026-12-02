# Corrections and departures: Hansen Chapter 2

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 2,
Conditional Expectation and Projection, pp. 12–60. Every formula was read from the page images.
Lean names are relative to `Hansen.ConditionalExpectation`; every book item is located in the
[source map](source-map.md).

## Printed errors

1. **§2.4, p. 16 — false as printed.** "the approximation `log(1 + x) ≃ x` is within 0.001 for
   `|x| ≤ 0.1`". At `x = 0.1`, `x − log(1.1) > 0.1 − 0.099 = 0.001` (indeed ≈ 0.0047), because
   `exp(0.099) ≥ 1 + 0.099 + 0.099²/2 > 1.1`. Counterexample: `log_approx_printed_false` (with
   `log_one_point_one_lt`). True statement: within 0.001 for `|x| ≤ 0.04`
   (`log_approx_corrected`, from the third-order bound of the logarithmic series); the `O(x²)`
   claim is proved with constant 2 on `|x| ≤ 1/2` (`eq_2_3`).

2. **§2.4, p. 17 — false as printed.** "the approximation error is less than 0.1 percentage points
   for `|p| ≤ 10`". At `p = 10`, `p − 100 log(1.1) > 0.1` (≈ 0.47). Counterexample:
   `pct_approx_printed_false`; true for `|p| ≤ 4`: `pct_approx_corrected`.

3. **Theorem 2.3, p. 22 — hypothesis too weak.** (2.8) is stated under "`E|g(X)| < ∞`", which does
   not make `g(X)Y` integrable, so `E[g(X)Y]` need not exist. Counterexample on `(0, 1)` with
   Lebesgue measure: `X = Y = U^{−1/2}`, `g(x) = x`; `Y` and `g(X)` are integrable but
   `g(X)Y = U⁻¹` is not (`theorem_2_3_printed_false`). The correct hypothesis is
   `E|g(X)Y| < ∞`, which (2.7) also needs for `E[g(X)Y | X]` to be defined (`theorem_2_3_cond`,
   `theorem_2_3`).

4. **§2.12, p. 27 — the two terms of Theorem 2.8 are described the wrong way round.** "the first
   term is the expected variance of the conditional expectation by education level. The second
   term is the variance after controlling for education." The first term `E[var[Y | X]]` is the
   expected squared error after controlling for `X` (within group, `cef_within_group`); the
   second, `var[E[Y | X]]`, is the variance of the conditional expectation (across group).
   Theorem 2.8 itself is right (`theorem_2_8`).

5. **§2.12, p. 26 — numeric slip.** "the conditional standard deviation for men's wages is 3.05
   and that for women is 2.81": these are the mean log wages of Table 2.2, not standard
   deviations. Empirical; not formalised.

6. **§2.12, (2.11), p. 27 — unstated condition.** `u = e/σ(X)` is defined only where `σ²(X) > 0`;
   `E[u | X] = 0` and `var[u | X] = 1` are proved under `σ²(X) > 0` almost surely and
   `E[u²] < ∞` (`eq_2_11`, `eq_2_11_repr`).

7. **§2.17, p. 33 — misprint.** The model without interactions is printed
   `β₁X₁ + ⋯ + β_pX_p + β_p`; the intercept is `β_{p+1}` ("`p + 1` coefficients"). Not a claim to
   formalise.

8. **Box "Invertibility and Identification", p. 37 — wrong cross-reference.** "Theorem 2.5 shows
   that the linear projection coefficient `β` is identified"; it is Theorem 2.9
   (`theorem_2_9_2`). The non-identification without invertibility is `eq_2_29_not_identified`.

9. **§2.26, p. 45 — weights reversed.** "a weighted average of the population expectation `μ` and
   the parent's height `X` with weights `β` and `1 − β`": the weights on `μ` and `X` are `1 − β` and
   `β`, as the displayed `P(Y | X) = (1 − β)μ + Xβ` shows (`regression_to_mean_weights`).

10. **§2.30, p. 50 — misprint in the treated-minus-untreated display.** The second integral is
    printed `∫ h(1, u)f(u | D = 0)du`; it is `∫ h(0, u)f(u | D = 0)du`. With `D` independent of `U`
    the difference is then the ACE (`ace_of_indep`); the Jennifer–George example shows the
    difference ($8.25) and the ACE ($7) differ when they are dependent (`jg_regression_vs_ace`).

11. **§2.32, p. 55 — overlapping cases.** `F*(u) = F(u)` "for `u ≤ τ`" and `1` "for `u ≥ τ`"
    overlap at `u = τ`, where `F*(τ) = 1 ≠ F(τ)` whenever `P[Y > τ] > 0`. Corrected:
    `F*(u) = F(u)` for `u < τ` (`censored_cdf`); counterexample `censored_cdf_printed_false`.

12. **§2.32, p. 56 — imprecise.** "we cannot calculate `μ` from `F*` except in the trivial case
    where there is no censoring `P[Y ≥ τ] = 0`": the relevant condition is `P[Y > τ] = 0`
    (`censored_mean_no_censoring`); when `P[Y > τ] > 0` the mean is not identified
    (`censored_mean_not_identified`). The survey's suggestion that "`α ≤ P[Y ≤ τ]`" should be strict
    is wrong: the quantiles are identified for every `α ≤ P[Y ≤ τ]`
    (`censored_quantile_identified`).

13. **Proof of Theorem 2.9, p. 58.** In part 4, "`‖E[Xe]‖ ≤ E‖Xe‖ = (E‖X‖²)^{1/2}(E[e²])^{1/2}`":
    the equality is an inequality (Cauchy–Schwarz). Part 5 (`X` contains a constant ⇒ `E[e] = 0`)
    is not proved in the text; it is (2.28) (`theorem_2_9_5`).

14. **Exercise 2.22, p. 60 — wrong subscript.** "omitted variable bias in the projection
    coefficient on `X₂`": `X₂` is the omitted variable; the bias is in the coefficient on `X₁`
    (`exercise_2_22`, with `ovb_short_long`).

15. Typographical: "imporant" (p. 46), "an constant" (Theorem 2.9.5), "omited" (Exercise 2.22),
    "attendence" (pp. 49–51).

## Departures in the formalisation

16. **Generality.** The CEF is Mathlib's conditional expectation given `σ(X)` for `X` taking
    values in any measurable space, with `m` obtained by Doob–Dynkin (`cefFn`); the density
    formula (2.6) is the special case. Theorems 2.2, 2.6 and 2.7 are also proved for arbitrary
    nested sub-σ-algebras (`theorem_2_2_sigma`, `theorem_2_6_sigma`, `theorem_2_7_sigma`).

17. **Integrability hypotheses.** Where Lean's conventions make a statement true without the
    book's moment condition (Lean's conditional expectation and integral of a non-integrable
    variable are `0`), the condition is omitted (`theorem_2_1`, `theorem_2_2`). Theorem 2.7 is
    stated for predictors with `E[g(X)²] < ∞` (otherwise the right side is infinite). Exercise
    2.5 assumes `E[e⁴] < ∞`, needed for the mean squared error of predicting `e²` to be finite.

18. **Assumption 2.1** uses `E[Xᵢ²] < ∞` for each component, equivalent to `E‖X‖² < ∞` for
    finitely many regressors. Theorem 2.9.6 is proved for every `r` (the text has `r ≥ 2`).

19. **Theorem 2.10** is stated as an equivalence (minimiser ⇔ formulas), assuming `var[X]`
    invertible (implied by Assumption 2.1 for `(X, 1)`); it is a corollary of
    `LS.LinearProjections.theorem_B_1_1`.

20. **Theorem 2.12** uses Mathlib's conditional independence and regular conditional
    distribution `condDistrib U X P` for `f(u | x)`; it needs the sample space to be standard
    Borel (a requirement of Mathlib's conditional independence characterisation) and the outcome
    function `h` to be measurable with `h(d, X, U)` integrable. The identity
    `∇m(d, x) = ACE(x)` holds for the version `m(d, x) = ∫ h(d, x, u)f(u | x)du` and almost every
    `x`; off the support of `(D, X)` the CEF is not identified, so no other statement is
    possible.

21. **Exercise 2.21, p. 60.** The extracted text reads the long regressions as `X₂` and `X₃`; the
    page has `X²` and `X³` (powers of the scalar `X`). Part (b)'s condition `γ₁ = θ₁ ⇔ θ₂ = 0`
    uses `E[X⁴] > 0`, which Assumption 2.1 implies (`exercise_2_21_b`).

22. **§2.24 "impossible to strictly rank".** Shown with scalar regressors and a positive definite
    second-moment matrix `[3 1 1; 1 1 0; 1 0 1]`, for which either bias can be the smaller one
    (`ovb_cannot_rank`, `ovb_example_posDef`), via the bias formulas `ovb_three_short` and
    `ovb_three_medium`.
