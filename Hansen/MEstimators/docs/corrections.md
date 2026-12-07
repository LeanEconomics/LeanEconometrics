# Corrections and departures: Hansen Chapter 22

Bruce E. Hansen, *Econometrics* (2022, manuscript pages), Chapter 22, pp. 761–771. Each item
gives what the book says, what is true, and the Lean names. The marriage example (p. 762), the
covariance estimators (p. 768) and the proofs (pp. 768–770) were checked on the page images.
Names are relative to `Hansen.MEstimators` unless qualified; "F6" is
`Econometrics.ExtremumEstimators` (`Foundations/ExtremumEstimators`), whose corrections file
records the departures of the general theorems restated here.

## Printed errors

1. **§22.3, p. 762: the probit intercept `+3.73`.** The printed fitted model is
   `P[married = 1] = Φ(0.031 education + 16.4(age/100) − 16.7(age/100)² + 3.73)`. With `+3.73`
   the index is at least `6.1` for every education `≥ 0` and every age in `[18, 80]`
   (`marriage_index_ge`: the age terms are at least `2.41` there), and `1 − Φ(6.1) < 10⁻⁸`
   (`marriage_tail`, from `1 − Φ(v) < φ(v)/v`, F3 `tn_millsUpper_gt`), so every fitted
   probability exceeds `1 − 10⁻⁸` (`marriage_printed_near_one`): everyone in the sample would be
   married with near certainty. With `−3.73` the index lies in `[−1.32, 0.92]` for education in
   `[0, 20]` (`marriage_corrected_index`) and every fitted probability is below `0.86`
   (`marriage_corrected_lt`, Birnbaum's bound F3 `mills_upper_le`). The intercept is presumably
   `−3.73`; this cannot be checked against the data here (the CPS estimates are empirical and
   not formalised).
2. **§22.3, p. 762: "an increasing yet concave function of age".** The index's age profile
   `16.4x − 16.7x²` (`x = age/100`) peaks at `x = 16.4/33.4`, i.e. age `8200/167 ≈ 49.1`
   (`marriage_index_strictMonoOn`, `marriage_index_strictAntiOn`), so for every intercept and
   education the fitted probability is strictly decreasing in age beyond `49.1`
   (`marriage_prob_strictAntiOn`), inside the sample range: "increasing" is false
   (`marriage_not_increasing`: the probability at age 60 is below that at age 50). Read as a
   statement about the index, "concave" is true; as a statement about the probability it is not
   formalised (checked by hand only: with the corrected intercept and 12 years of education,
   `Φ ∘ index` is convex in age near 18, where the index is about `−0.95` and
   `φ(z)(−z q'² + q'') > 0`).
3. **Theorem 22.5, (22.4), p. 767 (notation).** `ψ` denotes both the score and the exponent in
   `C δ^ψ`, and in Theorem 22.6 part 2 a regressor transformation `ψ(x)`. Recorded only:
   Theorems 22.5–22.6 are deferred (proposal decision 6). (F6 corrections 5.)

## Departures

4. **Theorem 22.1, condition 2 (p. 764).** `inf_{θ:‖θ−θ₀‖≥ε} S(θ) > S(θ₀)` is F6's
   `IsWellSeparatedMin` (an explicit gap `η > 0`), which avoids the junk value of `sInf` on empty
   or unbounded sets (F6 corrections 12). For `S` bounded below on `Θ` the two agree, with the
   empty case read as `inf ∅ = +∞` (`theorem_22_1_cond2_iff`). The remark that the condition
   excludes sequences with `S(θⱼ) → S(θ₀)`, `θⱼ ↛ θ₀`, is an equivalence for a minimiser `θ₀`
   (`wellSeparated_iff_seq`); uniqueness of the minimiser alone does not imply it on a
   non-compact `Θ` (`identified_not_wellSeparated`), and does on a compact `Θ` with `S`
   continuous (`identified_wellSeparated`), which is how Theorem 22.3's condition 5 is used.
5. **Theorem 22.2 (p. 764).** "Continuous in `θ ∈ Θ` with probability one" is read as
   `P(θ ↦ ρ(Y, X, θ) continuous on Θ) = 1`, with `ρ(·; θ)` measurable (F6 corrections 11);
   uniform convergence in probability uses outer measure (F6 corrections 6). The extension to
   time series (p. 765) is proved for ergodic stationary data (`theorem_22_2_ergodic`,
   `theorem_22_3_ergodic`); the clustered extension is not formalised.
6. **Theorem 22.4 (p. 766): Assumption 4 replaced; differentiability hypotheses added.** Hansen's
   proof turns the Lipschitz Assumption 4 into asymptotic equicontinuity (22.6) by PSE Theorem
   18.5, an empirical-process result deferred with Theorems 22.5–22.6 (proposal decision 6).
   `theorem_22_4` (F6) proves the theorem for i.i.d. data with a differentiable score whose
   derivative is continuous and dominated on a closed ball (Hansen's "sufficient condition for
   Assumption 3"); such a score satisfies Assumption 4 with `B` the derivative bound
   (`theorem_22_4_lipschitz`). The proof also needs (22.3) `E ψ(θ₀) = 0`, i.e. `∂S/∂θ = E ψ`,
   and `ψₙ(θ̂) = 0`, which need `ρ(y, x, ·)` differentiable: neither is in Hansen's hypotheses;
   both are hypotheses of `theorem_22_4` (integrable bound on `‖ψ‖` near `θ₀`, F6 corrections
   27). The remaining steps of Hansen's empirical-process proof are proved:
   `theorem_22_4_decomp` (`√n ψ(θ̂) = −vₙ(θ₀) + rₙ`) and `theorem_22_4_rn` (`rₙ = o_p(1)` from
   (22.6) and (22.7)), with (22.6) as a hypothesis (`IsAsympEquicontinuousAt`, instance
   `isAsympEquicontinuousAt_location`). (22.6) is stated with "for all large `n`" in place of
   `lim sup`; over all `ε > 0` the two are equivalent. `Q > 0` is `Matrix.PosDef`.
7. **(22.5), p. 768.** Hansen states no conditions for `V̂ = Q̂⁻¹Ω̂Q̂⁻¹`; consistency is proved
   (`eq_22_5`, F6) under uniform convergence in probability of `Q̂(θ)` and `Ω̂(θ)` on a ball around
   `θ₀` with limits continuous at `θ₀` (F6 corrections 28). The Newey–West sum
   `Σ_{1≤t−ℓ≤n}` is read with `1 ≤ t ≤ n` as well (`omegaNW`).
8. **Proof of Theorem 22.1, p. 768 (notation).** "We show that `S(θ̂) →p S(θ)` … this implies
   `θ̂ →p θ`" and, at the end, "`θ̂ →p θ` as stated": the limits are `S(θ₀)` and `θ₀`
   (`theorem_22_1_step1`, `theorem_22_1`).
9. **Exercises 22.2–22.4 (p. 771): implicit centring.** The covariance matrix asked for is that
   of Theorem 22.4 at the true `θ`, which needs the true `θ` to minimise `S(θ) = E g(Y − X'θ)`;
   at an interior minimiser `E[X g'(e)] = 0` is necessary (`exercise_22_2_center`), and it fails
   in general: for `g(u) = u⁴/4`, `X = 1` and a mean-zero two-point `e` with `E e³ = 2`,
   `S'(0) = −2` (`exercise_22_3_counterexample`). For `g(u) = 1 − cos u` the criterion is
   `2π`-periodic along an intercept, so identification fails on any `Θ` containing `θ₀` and
   `θ₀ + 2π` (`exercise_22_4_periodic`). (F6 corrections 20.) The sketches of Exercises 22.3(a)
   and 22.4(a) are not formalised.
10. **Exercise 22.1 (p. 771).** Part (a) is proved with respect to Lebesgue measure for an error
    with density `f` independent of `X`, in F6's `IsCondDensity` form (`exercise_22_1_a`). For
    part (c) the information identity `E[−(log f)''(e)] = E[(f'/f)²(e)]` needs `∫ f'' = 0`, proved
    from the integrability of `f'` and `f''` (`exercise_22_1_info`); with independence,
    `Q = Ω = I_f E[XX']` and `V = (E[XX'] I_f)⁻¹` (`exercise_22_1_c`). The exercise says only
    "`f` continuously differentiable"; the Hessian needs `f` twice differentiable
    (`exercise_22_1_hessian`), as Theorem 22.4's `Q` does.
11. **Probit (p. 762).** `Y ∈ {0, 1}` is a `Bool` (Hayashi Chapter 7's convention); the score and
    the convexity of the probit criterion are Hayashi's (7.3.21) and Example 7.6 with the sign of
    `ρ = −log f`.
