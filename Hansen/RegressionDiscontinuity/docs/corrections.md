# Corrections and departures: Hansen Chapter 21

Bruce E. Hansen, *Econometrics* (2022), Chapter 21, Regression Discontinuity. Each item states
what the book says, what is proved, and the Lean names (relative to
`Hansen.RegressionDiscontinuity`). Items 1–5 were listed by the survey; items 6–9 were found
here. All were checked on the page images.

1. **p. 751: "the sum of the first diagonal element from these two covariance matrix
   estimators, `[V̂₀]₁₁ + [V̂₀]₁₁`".** The second term should be `[V̂₁]₁₁`. The corrected
   estimator `rdVarHat` is the plug-in of the exact conditional variance
   `var[θ̂ | X] = [V₀]₁₁ + [V₁]₁₁` (`rd_cond_var`, `rd_varHat_eq_sum`) and is nonnegative
   (`rd_varHat_nonneg`). The printed sum is refuted: for any sample with an invertible right
   design, prediction errors equal to `1{Xᵢ ≥ c}` give `[V̂₀]₁₁ + [V̂₀]₁₁ = 0` while the variance
   estimator is positive (`rd_varHat_printed_false`; an invertible design exists,
   `rd_design_instance`).

2. **p. 748: "`m(x)` … equals `m₀(x)` for `x < c` and `m₁(x)` for `x ≥ 0`".** It is `x ≥ c`
   (`sharp_cef_right`); the printed range is false whenever `0 ≤ x < c`
   (`sharp_printed_x_ge_zero_false`, `c = 1`, `x = 0`).

3. **p. 753: `m(x, z) = m₀(x)1{x, c} + m₁(x)1{x ≥ c} + β'z`.** The first indicator is
   `1{x < c}` (`eq_21_7_cef`).

4. **§21.11, pp. 757–758: the regressions.** "A LL estimator `p̂(c+) − p̂(c−)` … can be obtained
   by local linear regression of `Y` on `D`" should read "of `D` on `X`" (on the two sides of the
   cut-off): `p̂` is `rdEst` with the treatment as the outcome (`frdEst`). "A locally weighted IV
   estimator of a regression of `Y` on `X` with instrument `D`" has the roles confused: it is the
   regression of `Y` on `D` with instrument `1{X ≥ c}` (and the running-variable terms as
   included exogenous regressors). The local constant (rectangular window) form is proved as
   Hansen Ch 12's Wald estimator (`frd_wald_eq_iv`, from `eq_12_28`); the local linear form is an
   open item.

5. **Theorem 21.2, p. 756: hypotheses.** The theorem assumes "`p(x)` is discontinuous at
   `x = c`", but (21.6) and the proof use the one-sided limits `p(c+)`, `p(c−)`; discontinuity
   gives neither their existence nor `p(c+) ≠ p(c−)`. The printed statement is false: with
   `c = 0`, `p(0) = 3/4` and `p(x) = 1/2` otherwise (a removable discontinuity), `Y₀ = 0`,
   `Y₁ = 1`, `m₀, m₁` are continuous and `θ` is independent of `D` given every `x`, yet
   `θ(0) = 1` while the right side of (21.6) is `0/0 = 0` (`theorem_21_2_printed_false`). The
   corrected theorem assumes that `p(c+)`, `p(c−)` exist and differ, and concludes that `m(c±)`
   exist with `m(c±) = m₀(c) + θ(c)p(c±)` (`theorem_21_2`, instance `theorem_21_2_instance`).
   The independence "of `θ` and `D` for `X` near `c`" is used in the proof as
   `E[θ1{D = 1} | X = x] = θ(x)p(x)`, i.e. **conditionally on `X = x`** (as p. 757 says, "at
   `X = x`"); the theorem assumes independence under the conditional law `κ x` for `x ≠ c` near
   `c` (`fuzzy_cef_eq`). No counterexample for an unconditional reading is claimed.

6. **p. 755: "the interval `59.1984 ± 13.8 = [45.4, 72.0]`".** The upper end is
   `59.1984 + 13.8 = 72.9984 ≈ 73.0` (`rd_window_printed_false`). Numeric slip; the empirical
   estimates are not checked.

7. **p. 752: "for the unnormalized rectangular kernel … replace the constant 0.58 with 1.00 …
   for the unnormalized Triangular kernel … with 1.42".** The exact constants are
   `(R_K/4)^{1/5}·√3 = (9/8)^{1/5} ≈ 1.024` and `(R_K/4)^{1/5}·√6 = 6^{1/5} ≈ 1.431`, with `R_K`
   the roughness of the normalized kernels (`rot_const_rect`, `rot_const_tri`; the scale factors
   come from `rd_est_rect`, `rd_est_tri`). The printed values are the rounded `0.58` times `√3`
   and `√6` (`rot_const_printed`: `0.58√3 ∈ (1.00, 1.01)`, `0.58√6 ∈ (1.42, 1.43)`); rounded
   correctly they are 1.02 and 1.43. (Hansen Ch 19's corrections 5 records that the normalized
   rectangular constant is `0.591`, outside the `[0.58, 0.59]` of its footnote 3.) The survey
   had listed these constants as "checked".

8. **p. 755: "`h = 8√3 ≃ 13.8`".** `8√3 = 13.856…`, i.e. 13.9 to one decimal
   (`rd_bandwidth_numbers`); the text truncates. The conversion itself (normalized rectangular at
   `h` = unnormalized rectangular at `√3h`) holds when no observation is at distance exactly
   `√3h` from `c`, because the normalized kernel of Table 19.1 is open at `±√3` while the
   unnormalized one of p. 752 is closed at `±1` (`rd_est_rect`). The triangular conversion
   (footnote 2, `√6`) holds without restriction (`rd_est_tri`).

9. **p. 758: "Let `s(θ̂)` be a standard error `m̂(c+) − m̂(c−)`. Then a standard error for `θ̂`
   is `s(θ̂)/|p̂(c+) − p̂(c−)|`."** (A word, "for", is missing.) This treats the estimated jump in
   the treatment probability as known. By the delta method the asymptotic variance of `θ̂` is
   `(V_mm − 2θV_mp + θ²V_pp)/Δp²` (`frdAvar`, `frd_avar_eq`; asymptotic distribution
   `frd_tendstoInDistribution`, `frd_limit_gaussian`). The printed formula agrees exactly when
   `θ(θV_pp − 2V_mp) = 0` (`frd_se_printed_iff`), in particular at `θ = 0`, so it is valid for the
   test of no effect; otherwise it is wrong, e.g. it understates the variance when `θ = 1`,
   `V_mp = 0`, `V_pp = 1` (`frd_se_printed_false`).

## Departures

* **Framework for pointwise CEFs.** Conditional expectations are defined only almost surely, so
  `m(c+)`, `m(c−)` need a version. The chapter's statements are proved for the conditional law
  `κ x` of the potential outcomes given `X = x` (`rdCondMean`); `rd_cef_eq_kernel` and
  `sharp_cef` show that, when the joint law of `(X, W)` is `law(X) ⊗ κ`, these are versions of
  `E[· | X]` (Mathlib's `condDistrib`), so the theorem applies to the CEF chosen by the kernel.
  Theorem 21.1 also assumes `Y₀, Y₁` integrable given `X = c`, so that `θ(c)` is defined.
* **One-sided limits** are Mathlib's `Function.rightLim`/`leftLim`; every theorem also proves
  the existence of the limits it uses (as `Tendsto` statements).
* **Estimation** is conditional on the design `X` (fixed `Xᵢ`), as in Hansen Ch 19's
  finite-sample results; invertibility of the one-sided weighted Gram matrices at `c` is a
  hypothesis wherever the estimator is used (instance `rd_design_instance`).
* **Exercise 21.1, estimation:** the estimator for `D = 1{X ≤ c}` is the negative of (21.2)
  when no `Xᵢ = c` (`exercise_21_1_est`); an observation at `c` changes sides.
* **(21.3)** is stated as the AIMSE formula of Ch 19 with `σ̄² = σ̂²(ξ₂ − ξ₁)` (`eq_21_3`); the
  pilot regression and `B̂` are not formalised.
