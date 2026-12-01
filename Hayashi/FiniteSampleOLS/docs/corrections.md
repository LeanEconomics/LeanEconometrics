# Corrections and departures: Hayashi Chapter 1

Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), Chapter 1, pp. 3–87. Every
formula was read from the page images. Lean names are relative to `Hayashi.FiniteSampleOLS`;
every book item is located in the [source map](source-map.md).

## Printed errors

1. **Analytical Exercise 7(b), p. 76 — false as printed.** The exercise asks to prove
   `Cov(β̂_GLS, q) = 0`, `q = β̃ − β̂_GLS`, for *any* unbiased estimator `β̃` with `Var(q)`
   nonsingular, by showing that otherwise `β̂ = β̂_GLS + Hq` (`H = −CV_q⁻¹`) would have a smaller
   variance than `β̂_GLS`, "in contradiction to Proposition 1.7(c)". Proposition 1.7(c) compares
   GLS only with *linear* unbiased estimators, and `β̂` is linear only when `β̃` is. For nonlinear
   unbiased estimators the claim is false. Counterexample (`gls_ex7b_printed_false`,
   `exercise_1_7_b_printed_false`): `n = K = 1`, `X = 1`, `V = 1`, `ε = ±1` with probability
   `1/2` each (mean 0, variance 1, so Assumptions 1.1–1.3 and (1.6.1) hold and `β̂_GLS = y`); the
   estimator `β̃(y) = y + sin(πy/2)` is unbiased for every `β`, yet at `β = 0`
   `Var(q) = 1` (nonsingular) and `Cov(β̂_GLS, q) = 1 ≠ 0`. Corrected statement, proved: for every
   *linear* unbiased `β̃ = Cy`, `Cov(β̂_GLS, β̃ − β̂_GLS) = 0`, with no condition on `Var(q)`
   (`gls_cov_linear_zero`, `exercise_1_7_b`); the hint's variance-reduction step is proved for
   arbitrary square-integrable `β̂`, `q` (`gls_hint_variance_reduction`, `exercise_1_7_b_hint`).
   Exercise 7(a) (`b` is linear) is unaffected (`exercise_1_7_a`).

2. **Footnote 16, p. 37.** "If `x ~ N(0, Iₙ)` and `A` is idempotent, then `x'Ax` has a
   chi-squared distribution with degrees of freedom equal to the rank of `A`" needs `A`
   symmetric. This is refuted in the shared layer F3 (`Econometrics.SamplingDistributions.
   gq_fn16_printed_false`, `A = [1 1; 0 0]`), which also proves the corrected statement
   (`gq_quadForm_idempotent`). Hayashi applies it only to the symmetric annihilator `M`, so
   Proposition 1.3 (`prop_1_3`) is unaffected.

## Imprecisions and added conditions

3. **(1.4.6), p. 38.** The acceptance region of Step 3 is the open interval
   `|t_k| < t_{α/2}(n − K)`, but (1.4.6) writes the confidence interval as closed. The two differ
   by the event `|t_k| = t_{α/2}`, which has probability zero (the `t` law has no atoms). We prove
   the coverage of the open interval, `1 − α` (`eq_1_4_6`), the event equality holding almost
   surely because `s² > 0` a.s.

4. **(1.2.19), p. 21 (stated without proof).** The leave-one-out formula needs `pᵢ ≠ 1`; when
   `pᵢ = 1` the sample without observation `i` does not have full column rank and `b⁽ⁱ⁾` is not
   defined. Proved with this hypothesis (`eq_1_2_19`, `alg_leave_one_out`).

5. **Proposition 1.5, p. 49.** The ML estimator exists only if `SSR > 0`: if `e = 0` the
   likelihood is unbounded as `σ̃² → 0`. Proved under `e'e > 0`, with uniqueness of the maximiser
   (`prop_1_5`); likewise (1.5.8), (1.5.17)–(1.5.19) and Review Question 1.5.3 assume positive
   sums of squared residuals.

6. **The Cramér–Rao inequality, p. 50, "under some regularity conditions … (not stated here)".**
   We prove it under explicit regularity conditions, which are the interchanges of
   differentiation and integration that the book describes: in covariance form
   (`cramer_rao_cov`: `E(s) = 0`, `E(θ̂s') = I`, `I(θ) > 0`) and in likelihood-ratio form
   (`cramer_rao`). Accordingly **Proposition 1.6** (`prop_1_6`) is proved for unbiased
   estimators of `β` with finite second moments that satisfy the regularity condition (the
   interchange for `β' ↦ E[β̂(Xβ' + ε)]`); `b` satisfies it (`cr_ols_regular`,
   `cr_prop_1_6_instance`). For the normal family this interchange in fact holds for every
   square-integrable estimator (an exponential-family argument), which is not formalised; the
   statement proved is therefore Proposition 1.6 for regular unbiased estimators, as the book's
   reliance on the Cramér–Rao inequality requires. The bound `2σ⁴/n` for `σ²` is proved the same
   way (`cr_sigma2_bound`, instance `cr_sigma2_instance`).

7. **Review Question 1.2.7 and p. 21.** The identity
   `1 − R² = (1 + nȳ²/Σ(yᵢ − ȳ)²)(1 − R²_uc)` and `R² ≤ R²_uc` need `Σ(yᵢ − ȳ)² ≠ 0`
   (`alg_one_sub_rsq`, `alg_rsq_le_rsqUc`); `0 ≤ R² ≤ 1` (p. 21) needs a constant in the column
   space of `X` and `y` not constant (`alg_rsq_bounds`).

8. **Proposition 1.1(c) and 1.7(c).** "Unbiased" is used, as in the proof on p. 29, as
   unbiased *for every* `β`; this forces `CX = I` (`moments_unbiased_CX`), which the proof uses.

9. **Proposition 1.4.** The `F` law needs `#r ≥ 1` (an empty restriction set has no `F` law);
   assumed (`prop_1_4`, `[Nonempty q]`).

## Departures in form

10. **Conditioning on `X`.** Everything in Chapter 1 is conditional on `X`. We formalise it
    conditionally on a *fixed realisation* of `X` (a deterministic `n × K` matrix of full column
    rank), with the error a random vector on a probability space whose moments
    (`ErrorMoments`: `E(ε) = 0`, `Var(ε) = σ²V`, `V > 0`; `V = I` is Assumption 1.4) or law
    (`ε ~ N(0, σ²Iₙ)`, Assumption 1.5 with (1.4.1)) are given. Each conditional statement then
    holds for every such `X`, which is how the book's "conditional on `X`" statements are to be
    read; that the laws of `z_k`, `t_k` and `F` do not depend on `X` (Review Question 1.4.1) is
    `review_1_4_1`. The unconditional versions via the law of total expectation are proved with
    Mathlib's conditional expectation `μ[· | m]` for any sub-σ-algebra `m` (Hayashi's case
    `m = σ(X)`): (1.1.8), (1.1.9), (1.3.2), (1.3.3) and Review Questions 1.1.3, 1.1.6, 1.3.4
    (`Conditioning`). Non-vacuity of `ErrorMoments` and of the normal model: Gaussian errors
    (`moments_gaussian`, `cr_errorMoments`).

11. **Derivatives.** The gradient (1.2.3), the score (1.5.13) and the Hessian (1.5.14) are stated
    as directional derivatives (`HasDerivAt` along a direction `d`), which determine the
    gradient and Hessian entries.

12. **General index sets.** The algebra of §1.2, FWL (Exercises 3–4), restricted least squares
    (Exercise 5), the `F` statistics and GLS are stated for arbitrary finite index sets of
    observations, regressors and restrictions, so that Hansen's Chapters 3–5 and 8–9 can import
    them. The Cobb–Douglas duality of §1.7 is stated for any finite number of inputs.

## Numeric checks (no errors)

13. The printed statistics agree with their printed inputs to the printed precision
    (`cost_printed_values`): `K/n = 2/13 ≈ 0.154` (p. 22); `F = 0.57` (p. 66); `t = −0.65 =
    −0.22/0.34` (p. 66); returns to scale `≈ 1.4 = 1/0.72` (p. 66); `t = −16` for
    `(0.72 − 1)/0.017 = −16.47` (p. 67, rounded to an integer). The survey's checks of Review
    Questions 1.2.7, 1.4.7 and Exercises 4(d), 4(e), 5(b), 6(b) are confirmed by the proofs
    (`review_1_2_7`, `review_1_4_7`, `exercise_1_4_d`, `exercise_1_4_e`, `exercise_1_5_b`,
    `exercise_1_6_b`).
