# Corrections and departures: Hayashi Chapter 8

Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), Chapter 8, pp. 507–556. Every
formula was read from the page images. Lean names are relative to
`Hayashi.MaximumLikelihoodExamples` unless prefixed; F1, F3, F6 and Ch 7 are as in the
[source map](source-map.md), which locates every book item.

## Printed errors

1. **Footnote 3, p. 515 — wording.** "Since this rules out any saddle points or local minima,
   having more than two local maxima is impossible" should read "more than one local maximum":
   two local maxima would force a saddle point or a local minimum between them, and the
   conclusion drawn (a stationary point is the global maximum) needs uniqueness. Checked on the
   page image. Orme's result itself (the Hessian of the truncated-regression likelihood is
   negative semidefinite at every critical point) is deferred (proposal decision 6), so the
   footnote is not formalised.
2. **p. 523 — cross-reference.** "It is left as Review Question 2 to show that the last term can
   be written as (8.4.9)": §8.4 has a single review question, Review Question 1 (p. 525), which
   is the proof of (8.4.9). Formalised as `eq_8_4_9`.

No other printed error was found: the scores and Hessians (8.1.7)–(8.1.8), (8.2.15)–(8.2.16),
(8.3.11)–(8.3.12), Review Questions 8.1.1, 8.2.1, 8.2.2(b), 8.3.1, (8.1.11), (8.2.18), (8.4.13),
(8.5.17)–(8.5.18), (8.5.23), (8.7.13) and Analytical Exercise 3(e) are proved as printed.

## Departures

3. **Logit asymptotic normality, `Θ`.** Condition (1) of Proposition 7.9 is met on p. 510 with
   `Θ = ℝᵖ`, but the logit ML estimator need not exist in a given sample (perfect prediction, e.g.
   all `y_t = 1` with an intercept), while F6's Proposition 7.9 is stated for an extremum
   estimator defined in every sample. `logit_normal` and `eq_8_1_13` therefore take any convex
   `Θ` with `θ₀` interior on which `θ̂` is an extremum estimator; the instance
   (`logit_normal_instance`) uses `Θ = [−1, 1]` and F6's Lemma 7.1 for a measurable maximiser.
   Consistency over `Θ = ℝᵖ` itself is `logit_consistent` (a maximiser exists with probability
   approaching one).
4. **Footnote 2, p. 510 — proof.** Hayashi bounds `Λ(1 − Λ)` below on a compact set; since
   `Λ(1 − Λ) > 0` everywhere, `footnote_2` instead uses that `x'h ≠ 0` with positive probability
   for `h ≠ 0` (Ch 7's `ebas_measure_ne`). The statement is the book's.
5. **The model's conditional distribution.** Logit consistency and normality use F6's
   `IsCondDensity` (counting measure on `{0, 1}`); the expectations under it are computed by the
   new law of total expectations `mle_integral_bool`.
6. **p. 515 — "the Hessian is not everywhere negative semidefinite … So `Q̃ₙ(δ, γ)` is not
   concave."** The first claim is `trunc_hess_not_nsd` (one regressor, `x = 1`, `c = 0`, `δ = 0`,
   `γ = 1`, a large observation `y`). The second (non-concavity of the sample objective) follows
   from it but is not stated separately.
7. **p. 516 — identification of the truncated regression.** "Given `(y_t, x_t)`, the value of
   `f̃(y_t | x_t; δ, γ)` is different for different values of `γ`" is imprecise pointwise (for a
   fixed observation two values of `γ` can give the same density value). The precise statement
   used is that the conditional densities, as functions of `y` on `(c, ∞)`, determine `γ` and
   `x'δ` (`trunc_ident_pointwise`), so that with nonsingular `E(xx')` they differ with positive
   probability for `(δ, γ) ≠ (δ₀, γ₀)` (`trunc_ident`).
8. **Truncated regression, not formalised.** The dominance condition of footnote 4 and the
   consistency assembly (Proposition 7.5); the conditional information matrix equality
   `E[ss' | x] = −E[H | x]` (p. 516; it needs the third and fourth moments of the truncated
   normal, which F3 does not provide; `E[s | x] = 0` is `trunc_score_mean`); conditions (4)–(5)
   of Proposition 7.9 and (8.2.17), which Hayashi leaves open (footnote 5).
9. **Tobit density (8.3.6).** The mixed density is formalised as a density with respect to
   Lebesgue measure on `(c, ∞)` plus a unit atom at `c` (`eq_8_3_6`, in `lintegral` form for every
   nonnegative measurable function of `y`).
10. **The multivariate normal density (8.4.6).** Mathlib v4.34.0 has the multivariate Gaussian
    law but not its Lebesgue density; `mvrDens` is the printed formula, and everything about the
    likelihood is proved from it (its logarithm is `eq_8_4_6_7`).
11. **ML = OLS, positive definiteness.** Hayashi assumes `Ω̂(Π)` positive definite, appealing to
    Analytical Exercise 2 (true with probability one for large `n`). `mvr_ml_eq_ols` assumes
    `Ω̂(Π̂)` positive definite in the given sample (it then holds for every `Π`), and Analytical
    Exercise 2 is proved separately (`exercise_8_2`).
12. **(8.7.10).** Hayashi derives the law of `y₀` from the MA(∞) representation. `eq_8_7_10`
    proves the defining property instead: `N(c/(1 − φ), σ²/(1 − φ²))` is invariant under the
    transition `y ↦ c + φy + ε`, `ε ~ N(0, σ²)` independent (convolution of Gaussians).
13. **Analytical Exercise 3(c), p. 554.** The hint uses "the fact from matrix algebra noted in
    Exercise 1" (`|A + B| ≥ |A|` for positive semidefinite `A`, `B`), but "minimized *only if*"
    needs the strict version, which holds for `A` positive definite (`mvr_det_add_strict`; here
    `A = Γ₀⁻¹Σ₀(Γ₀⁻¹)'` is) and fails for positive semidefinite `A`
    (`mvr_det_add_strict_needs_posDef`: `A = B = diag(1, 0)`).
14. **FIML invariance (p. 534).** Proved for the likelihood itself: renormalising the equations by
    any nonsingular `D` leaves (8.5.19) unchanged (`fiml_invariant`, with `|Γ| ≠ 0`); the
    invariance of ML estimators in general is F6's `ml_invariant`. The claim that 3SLS and 2SLS
    are not invariant is not formalised.
15. **LIML.** The LIML `k` (the smallest root of `W̃W⁻¹`) is formalised as the minimum of the
    variance ratio `b'W̃b/b'Wb` (`limlK`). Hayashi cites Davidson–MacKinnon for the derivation of
    the closed form (8.6.9)–(8.6.11), for `LR = n log k` (8.6.12) and for `k = 1` in the
    just-identified case. The first two are not formalised. Proved: `W̃ − W` is positive
    semidefinite (`liml_W_sub`), hence `k ≥ 1` (`liml_k_ge_one`); `k = 1` (and `n log k = 0`) when
    `W̃ − W` is singular (`liml_k_eq_one`), which is the case when the equation is just identified
    (`liml_just_identified`, a dimension count); the `k`-class identities for OLS and 2SLS.
16. **Proposition 8.1.** Parts (a)–(b) (consistency and asymptotic normality of FIML, equivalence
    to 3SLS) and the `χ²` limit of part (c) are stated by Hayashi without proof (citing Amemiya
    1985 and Hausman 1975) and are not formalised; the LR statistic, its nonnegativity and its
    degrees of freedom are (`eq_8_5_25`, `eq_8_5_26`), and identification is Analytical
    Exercise 3.
17. **Review Question 8.7.1(b)–(d).** Formalised with `ε_t ~ N(0, σ²)` independent of the past
    `σ`-algebra and the regressors any measurable function of the past (covering AR(1) and
    AR(p)); the conditional expectation of each score element is zero.
18. **Review Question 8.6.1(b).** The probability limits are formalised as limits of given
    sequences (`review_8_6_1_b`), with the population moments `E(y₂ε₁) = σ₁₂`, `E(y₂v) = σ₂₂`
    in `review_8_6_1_hint`.
