# Corrections and departures: Hansen Chapter 18

Bruce E. Hansen, *Econometrics* (2022), Chapter 18, Difference in Differences. Each item states
what the book says, what is proved, and the Lean names (relative to
`Hansen.DifferenceInDifferences`).

1. **Theorem 18.1, p. 657: the hypotheses are insufficient (false as printed).** Under Conditions
   1–4 the book concludes that the coefficient `θ` of the two-way within regression is the
   average causal effect; its proof says that "under Conditions 3 and 4 [the projection
   coefficients] equal the linear regression coefficients". Condition 3 (`E[Xᵢₜεᵢₛ] = 0`) and
   Condition 4 (`Dᵢₜ ⫫ εᵢₛ | Xᵢ₁, …, X_iT`) do not give `E[D̈ε̈] = 0`:
   `E[Dε] = E[E[D | X]E[ε | X]]` need not vanish when `E[ε | X] ≠ 0`.
   Counterexample `theorem_18_1_printed_false`: `W` uniform on `{−1, 0, 1}`, `T = 2`,
   `X = (W, 0)`, `D = (1{W ≠ 0}, 0)`, `ε = (W² − 2/3, 0)`, `u = 0`, `v = 0`. Conditions 1–4 hold
   (and `E[εₛ] = 0`), Condition 2 with `E[Z̈ₜZ̈ₜ'] = diag(1/18, 1/6)`, yet the projection
   coefficient on `D̈` is `θ + 1` for every `θ` and `β`.
   Corrected `theorem_18_1`: Condition 3 strengthened to strict mean independence
   `E[εᵢₛ | Xᵢ₁, …, X_iT] = 0`. Then `E[εₛ] = 0`, `E[Xₜεₛ] = 0` (Theorems 2.1 and 2.3) and
   `E[Dₜεₛ] = 0` (Theorem 2.12 applied to `h(d, x, e) = 1{d}e`, as in the book's proof), so
   `E[Z̈ₜε̈ₜ] = 0` (`idn_cov_zero`) and the projection coefficient is `(θ, β')'`
   (`idn_C_decomp`, `idn_projCoef_unique`). Instance: `idn_theorem_18_1_instance`.
   Departures in form: the two-way within transformation (17.65) is used in its population form
   `Ÿₜ = Yₜ − Ȳ − E[Yₜ − Ȳ]` (`didW`; the cross-section means of the sample transformation
   `Hansen.PanelData.tivTW` replaced by expectations), which removes the individual effect
   pointwise (no moment condition on `uᵢ`) and the time effects in mean (`idn_model_within`);
   the projection is pooled over the periods, and Condition 2 is used through the pooled sum
   (`idn_Q_posDef`); the treatment is binary, as in Theorem 2.12. Given Condition 1 the
   structural function is linear, so the conditional average causal effect is `θ` for every
   value of `X` (third conclusion of `theorem_18_1`); the content of the theorem is that the
   projection coefficient equals it.

2. **§18.9, p. 665: the Moulton factor restated without its hypothesis (false as printed).** The
   text recalls (4.53) as `V_β̂ = (X'X)⁻¹σ²(1 + ρ(N − 1))` for errors "independent of the
   regressors" with variance `σ²` and within-group correlation `ρ`, omitting the hypothesis of
   (4.53) that the regressors are constant within clusters. Counterexample
   `inf_moulton_printed_false`: one cluster of `N = 2`, `σ² = 1`, `ρ = 1/2`, `X = (1, −1)'`; the
   exact variance `(X'X)⁻¹X'DX(X'X)⁻¹` is `1/4`, the printed formula gives `3/4`. With the
   hypothesis: `inf_moulton` (Hansen's `eq_4_53`).

3. **Exercise 18.1(a), p. 666, and p. 656: "individual-level fixed effects are orthogonal to any
   variable demeaned at the state level" (false as printed).** Read literally, the claim fails
   for a variable that varies across individuals within a state, even in a balanced panel
   (`two_orth_individual_printed_false`: one state, two individuals, one period,
   `W = (1, 0)`). It holds for variables that vary at the state–time level, like the treatment
   `D` the text has in mind (`two_orth_individual`, `exercise_18_1_a`). "Demeaned at the state
   level" is formalised as the residual on the state and time dummies, unique by
   `two_resid_unique`.

4. **§18.6, p. 662: "this model has `2N + T` coefficients and is identified as long as `T ≥ 4`"
   (imprecise).** The nuisance coefficients `uᵢ, vₜ, wᵢ` of (18.6) number `2N + T` but have
   exactly two exact collinearities (`trd_kernel`: `uᵢ = −α`, `vₜ = α + βt`, `wᵢ = −β`), so the
   model has `2N + T − 1` free coefficients including `θ`. `θ` is identified iff `D` is not in
   the span of the nuisance regressors (`trd_theta_identified`). For `T = 2` it never is
   (`trd_T2_not_identified`); a control unit together with a unit whose treatment path is not
   affine in `t` suffices (`trd_identified`), already for `T = 3` (`trd_T3_instance`; Hansen's
   `T = 4`: `trd_T4_instance`); a treatment affine in `t` for every unit is never identified,
   whatever `T` (`trd_affine_not_identified`). So `T ≥ 4` is neither necessary nor sufficient.
   With `N = 2` the count `2N + T ≤ NT` gives `T ≥ 4` while `2N + T − 1 ≤ NT` gives `T ≥ 3`
   (`trd_count_two`).

5. **Exercise 18.5, p. 667 (cosmetic).** The periods are printed "2001-2010" and "2010-2020",
   overlapping at 2010, while the dummy is for "2011-2020". Not formalised. The computations
   (a)–(c) need no balance: the regression's cell means are the averages over the counties of
   each state–period cell, which are the table entries whatever the numbers of counties
   (`exercise_18_5_a`, `exercise_18_5_bc`).

6. **Table 18.1, p. 654 (sign convention).** The "Difference" column (`2.95`, `0.20`) is
   Pennsylvania minus New Jersey, the opposite sign to `β₁` in the table of p. 656 and in (18.2)
   (`−2.9`); differencing that column gives `0.20 − 2.95 = −2.75`, while the corner entry is the
   difference in differences `+2.75` (`bsc_table_18_1`).

7. **Least squares with collinear dummies (departure in form).** The regressions (18.1) with
   state and time dummies, (18.3)–(18.4) with individual and time dummies, and the unbalanced
   regressions of Exercise 18.1(b) contain the dummy-variable trap when written with full sets of
   dummies. Least-squares fits are therefore defined as minimisers of the sum of squared
   residuals (`twoIsLS`), characterised by the normal equations without any rank condition
   (`two_isLS_iff`); the coefficient on the treatment is unique when the residual of `D` on the
   dummies is nonzero (`two_theta_eq`). The OLS estimator of (18.1) with `(1, State, Time, D)`
   is one such fit (`two_ols_isLS`).

8. **Exercises 18.2–18.4 (departures in form).** Exercise 18.2(d) ("under which assumptions")
   is answered by the identity `θ̂ = θ + β₂ + (ē_NJ,1 − ē_NJ,0)` in the model (18.1)
   (`exercise_18_2_d`): the regression without `Time` is appropriate when there is no time
   effect. Exercise 18.3 ("describe how to estimate `θ`") is answered by the two-way within
   transformation followed by IV, with the exact error formula (`exercise_18_3`). Exercise 18.4
   ("explain why") is answered by linear dependence with all interactions and linear
   independence with one dropped (`exercise_18_4_treated`, `exercise_18_4_control`), stated with
   coefficient functions supported on the admissible interactions.

9. **§18.9, p. 666: "singular and highly biased towards zero".** Singularity is proved for any
   regressor nonzero in only one cluster (`inf_cluster_singular`), including the single treated
   unit (`inf_single_cluster`, where the standard error of the sub-group mean is algebraically
   zero) and the unit-specific trends of §18.6 clustered by unit (p. 662). The bias claim is a
   distributional statement about the reported treatment standard error and is not formalised.

10. **Misprints (not formalised).** p. 665: "Foote and Gootz" for Foote and Goetz; p. 655
    "Pennsylvnia"; p. 657 "intrepret", "asumption".
