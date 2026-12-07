# Corrections and departures: Hansen Chapter 27

Bruce E. Hansen, *Econometrics* (2022, manuscript pages), Chapter 27, Censoring and Selection,
pp. 853–869. Each item gives what the book says, what is true, and the Lean names (relative to
`Hansen.CensoringSelection`). All items were checked on the page images; items 6, 7 and 11 were
not in the survey.

## Printed errors

1. **p. 864, joint density: `f(y, S = 1 | x, z) = (1 − F(s* | y, x, z))f(y | x, z)`.** After
   integrating `s*` over `(0, ∞)` the variable `s*` cannot remain; the factor is
   `1 − F(0 | y, x, z) = P[S* > 0 | Y = y]`. Corrected: `heck_cond_prob` (the factor equals
   `1 − F(0 | y)` and `Φ((z'γ + σ₂₁σ⁻²(y − x'β))/√(1 − σ₂₁²/σ²))`), `heck_joint`
   (`P[Y* ∈ A, S = 1] = ∫_A (1 − F(0 | y)) dN(x'β, σ²)`).
2. **p. 864: "The selection probability is `P[S = 0 | x, z] = 1 − Φ(z'γ)`."** That is the
   non-selection probability; the selection probability is `P[S = 1 | x, z] = Φ(z'γ)`:
   `heck_selection_prob`.
3. **p. 861, CQR: "the criterion is not globally concave so numerical minimization is not
   guaranteed to converge".** For minimisation the relevant property is convexity (as said for
   CLAD on p. 860): `cqr_not_convex` (every `τ ∈ (0, 1)`, CLAD at `τ = 1/2`). The literal
   statement is also true (`cqr_not_concave`) but irrelevant.
4. **p. 867, Exercise 27.2: "we say that `Y` is capped from above … the mis-measured
   observation".** Observations with `Y* > τ` are missing, so the sample is truncated, not
   capped (censored; contrast Exercise 27.10). Formalised as truncation: `exercise_27_2_a`–
   `exercise_27_2_c`.
5. **p. 867, Exercise 27.3(b): "Is `β̂` consistent for `β̂`?"** Read "for `β`":
   `exercise_27_3_b` (not consistent: the limit is `β + σλ(β/σ)` with an intercept only).
6. **pp. 864–865: the conditional variance of `S*` given `Y` printed as `1 − σ₂₁/σ²`** (in
   `N(Z'γ + σ₂₁σ⁻²(Y − X'β), 1 − σ₂₁/σ²)`, in the joint density and in the log likelihood). The
   residual variance of `u` given `e` is `var u − cov(u, e)²/var e = 1 − σ₂₁²/σ²`:
   `heck_condDistrib`; counterexample `heck_var_printed_false` (`e = 2u`: true variance `0`,
   printed `1/2`). `heckDens`, `heckLogLik` use the corrected variance.

## Imprecise claims (corrected statement proved)

7. **p. 858: "`Σ_{Yᵢ=0} XᵢXᵢ'λ'(−Xᵢ'γ)` is negative definite because `λ'(u) < 0`".** It is
   negative semidefinite (`tobit_hess_nsd`), and negative definite when the regressors of the
   censored observations span `ℝᵏ` (`tobit_hess_nd`); without that it fails (no censored
   observation gives the zero matrix): `tobit_hess_nd_printed_false`. The concavity conclusion
   (27.5) is unaffected (`tobit_olsen_concave`).
8. **p. 859: "As the censoring probability `F(−m(x))` is globally identified the function
   `m(x)` is globally identified".** This needs `F` strictly increasing. Corrected:
   `ident_np` (full support of `m` and strictly increasing `F`); counterexample with mean-zero
   errors `±1` and `m(x) = x`: `ident_np_needs_strictMono`.
9. **p. 866, Honoré: "If the errors `(e_{i1}, e_{i2})` are independent of `(X_{i1}, X_{i2}, u_i)`
   then the distribution … is symmetric".** Exchangeability of `(e_{i1}, e_{i2})` is needed:
   `honore_symmetry` (exchangeable errors), counterexample `honore_needs_exchangeable`. Also, the
   law of `(Y*₁, Y*₂)` given `X` depends on `u`; the axis of symmetry does not.
10. **p. 866: the 45° line "through the point `(ΔX'β, 0)`".** With `ΔX = X₂ − X₁` the axis is
    `y₂ − y₁ = ΔX'β`, through `(−ΔX'β, 0)` (the printed point corresponds to `ΔX = X₁ − X₂`):
    `honore_symmetry`, `honore_point_printed`.
11. **p. 856, `m* ≤ m ≤ m#` "with strict inequality if the censoring probability is
    positive".** Under normality the censoring probability is always positive and the strict
    inequalities hold: `cens_mean_order` (F3 `tn_mean_order`). Not an error.

## Departures (formalisation choices)

12. Regressors are held fixed (`X = x`, `Z = z`) and the errors are random variables with the
    stated law; conditional means given selection are integrals under Mathlib's conditional
    measure `P[|S = 1]` (`eq_27_3`, `eq_27_6`, `eq_27_7`). Exercise 27.3(a) uses random regressors
    independent of `e`.
13. Greene's formula (27.4) is proved for a mean-zero Gaussian vector `X`, an independent normal
    error and `E[XX']` nonsingular, in the form `E[XY] = (1 − π)E[XX']β` and
    `E[XX']⁻¹E[XY] = (1 − π)β` (`eq_27_4`).
14. Tobit consistency (`tobit_consistent`) is proved in Olsen's/Hayashi's parameter `(δ, γ)` with
    `E y² < ∞` assumed; `tobit_consistent_model` derives it from the model (`tan_memLp_y`). The
    asymptotic normality cited to Amemiya (1973) is `tobit_asymptotic_normality` (F6
    `prop_7_9`): the estimator maximises over a convex `Θ ⊆ {γ > 0}` containing a ball around
    `λ₀` (compact in the instance, so a maximiser exists for every sample), and `E‖x‖⁴ < ∞` is
    assumed for the square integrability of the score.
15. Heckit: the two-step estimator is formalised as the just-identified stacked GMM estimator
    (identity weight) over a compact parameter set `B` containing a ball around `θ₀`; it equals
    the two-step estimator whenever the latter lies in `B` (`hka_twoStep_isMax`). Heckman's
    consistency and asymptotic normality (`heckit_consistent`, `heckit_asymptotic_normality`,
    Hansen Ch 13 `prop_13_1` with its regularity conditions verified) assume Gaussian `(u, e)`
    independent of `(x, z)`, `E|xⱼ|⁴, E|zᵢ|⁴ < ∞`, `E zz'` nonsingular and
    `M = E[Φ(z'γ₀)W₀W₀']` nonsingular (the text states no conditions); the selection indicator is
    a real in `{0, 1}` and `y = S·Y*`. The variance algebra is `heckit_sandwich_just`,
    `heckit_avar_block`, `heckit_avar_exog`, combined in `heckit_avar_generated`.
16. Exercises 27.4–27.5 (NLLS): identification is proved pointwise in `x` (`exercise_27_4`,
    `exercise_27_5`); the estimators' asymptotics are those of Hansen Ch 23 / F6.
17. CLAD and CQR distribution theory: deferred (proposal decision 6).
