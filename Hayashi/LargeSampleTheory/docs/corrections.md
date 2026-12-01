# Corrections and departures: Hayashi Chapter 2

Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), Chapter 2, pp. 88–185. Every
formula was read from the page images. Lean names are relative to `Hayashi.LargeSampleTheory`
unless prefixed with `F4` (`Econometrics.Asymptotics`) or `F5` (`Econometrics.ErgodicStationary`);
every book item is located in the [source map](source-map.md).

## Printed errors

1. **Lemma 2.1, p. 91 — false as printed** (corrected in F4). "`zₙ →d z` and the `s`-th moments
   converge to a finite limit ⇒ the limit is the `s`-th moment of `z`" needs uniform
   integrability; `zₙ = n` with probability `1/n` refutes it. Corrected and refuted in F4:
   `F4.lemma_2_1`, `F4.lemma_2_1_printed_false`. Analytical Exercise 10(d) relies on the
   printed lemma; its conclusion (mean `0`, `Avar(ȳₙ) = σ²(1 + θ₁ + θ₂)²`) is true and is proved
   here directly, by writing `Σₜ yₜ = (1 + θ₁ + θ₂) Σₜ εₜ` up to four end terms and using the
   Lindeberg–Lévy CLT (`exercise_2_10_d`, `exercise_2_10_d_avar`).

2. **Proof of Lemma 2.5, p. 94** (corrected in F4): the vector mean value theorem invoked is
   false (`F4.lemma_2_5_mvt_false`); the lemma itself is proved (`F4.lemma_2_5`).

3. **Analytical Exercise 10(c), p. 173 — false for `n = 1`.** The exercise asks to show
   `Var(√n ȳₙ) = γ₀ + 2[(1 − 1/n)γ₁ + (1 − 2/n)γ₂]` for the MA(2) process. By (6.5.2)
   (`F5.eq_6_5_2`) `Var(√n ȳₙ) = γ₀ + 2Σ_{j=1}^{n−1}(1 − j/n)γⱼ`; for `n = 1` this is `γ₀`
   while the printed formula gives `γ₀ − 2γ₂`. Corrected statement, proved for `n ≥ 2` and any
   covariance-stationary process with `γⱼ = 0` for `j ≥ 3`: `exercise_2_10_c`.
   Counterexample: `yₜ = εₜ₊₂ + εₜ` with i.i.d. `N(0, 1)` errors is covariance stationary with
   `γ₀ = 2`, `γ₂ = 1`, and `Var(√1 ȳ₁) = 2 ≠ 0` = the printed value
   (`exercise_2_10_c_printed_false`).

## Imprecise statements

4. **Proposition 2.6 (White's test), p. 132.** Condition (c), "a certain condition holds on the
   moments of `εᵢ` and `xᵢ`", is not a statement, and the book proves nothing (it cites White,
   1980). Proposition 2.6 is not formalised (the source map gives explicit sufficient conditions
   and the missing steps); White's test in Hall–Heyde generality is deferred (proposal
   decision 6). What the section derives is proved: (2.7.1) and (2.7.2), the
   consistency of `Ŝ − s²S_xx` and of `cₙ` for `0` under conditional homoskedasticity
   (`eq_2_7_1`, `eq_2_7_2`), and the counts `m` of Example 2.7 and Review Question 2.7.1
   (`example_2_7`, `review_2_7_1`).

5. **Proposition 2.1(c), p. 113**, says "under Assumption 2.2"; `Σ_xx⁻¹` is the probability
   limit of `S_xx⁻¹` only when `Σ_xx` is nonsingular (Assumption 2.4). `prop_2_1_c` assumes
   Assumptions 2.1–2.4.

6. **(2.3.7), p. 114**: `b − β = S_xx⁻¹ḡ` holds only when `S_xx` is nonsingular (the book assigns
   `b` an arbitrary value otherwise, p. 111). Here `b = S_xx⁻¹s_xy` with Lean's convention
   `A⁻¹ = 0` for singular `A`, the identity valid for every sample is
   `b − β = S_xx⁻¹ḡ + (S_xx⁻¹S_xx − I)β` (`setup_b_sub_beta`; (2.3.7) is `eq_2_3_7`), and the
   extra term is shown to be negligible even after multiplication by `√n`
   (`setup_plim_inv_mul_sub`), since `P(det S_xx = 0) → 0` (`setup_prob_det_eq_zero`).

7. **Proposition 2.2, p. 115, and Assumption 2.7, p. 126**: under Assumption 2.7 the moment
   `E(εᵢ²)` is automatically finite and equal to `σ²` (`homo_integral_sq`); no separate
   assumption is needed. Proposition 2.5 is proved without Assumption 2.6, as the book notes
   (p. 128).

## Departures (generalisations and added hypotheses)

8. **Proposition 2.9, p. 142** is proved for every `p` under the ergodicity condition of
   Analytical Exercise 9 (the book's own exercise), both with the known mean `0` in `γ̂ⱼ`
   (allowed by the book, p. 142: `prop_2_9_gamma`, `prop_2_9_rho`, Box–Pierce and Ljung–Box
   `eq_2_10_4_p`, `eq_2_10_5_p`) and with the sample mean `z̄ₙ` of (2.10.1) as printed
   (`prop_2_9_rho_mean`, `eq_2_10_4_mean`, the case `xₜ = 1` of Proposition 2.10). No fourth
   moment is assumed: as in the book, `E(εₜ²εₛ²) = σ⁴ < ∞` (`s < t`) follows from own conditional
   homoskedasticity alone, here by a truncation argument (`serial_integral_mul_condExp`,
   `serial_sq_mul_sq`). The hypotheses are bundled in `SerialHyp`, with an i.i.d. Gaussian
   instance (`serial_instance`). The non-ergodic version (Hall and Heyde, Theorem 6.7, which the
   book cites) is not formalised.

9. **Proposition 2.3(c), p. 122**: the book assumes `a(·)` with continuous first derivatives.
   `prop_2_3_c` assumes only differentiability of `a` at `β` and entrywise continuity at `β` of
   the matrix function `A(·)` that equals the derivative at `β`; the book's case is a special
   case.

10. **Proposition 2.11, p. 162**: the hypothesis `E(εₜ⁴) < ∞` is not needed; finite variance
    suffices (the Lindeberg–Feller CLT of F4, `F4.eq_2_12_11`, F4 corrections 18). `prop_2_11`,
    `time_review_2_12_1` and `time_t_clt` assume only `E εₜ² < ∞` (and `σ² > 0` for the
    `t`-values).

11. **Proposition 2.A.1, p. 165**: the Lindeberg condition the book adds follows from
    Assumptions 2.A.1–2.A.2 (F4 corrections 17, `F4.fixreg_sqrt_n_gbar`).

12. **Hayashi's definition of ergodicity, p. 101**, is a mixing condition, strictly stronger than
    ergodicity (F5 correction 1, `F5.erg_hayashi_strictly_stronger`). Assumption 2.2 is
    formalised with ergodicity (`F5.IsErgodicProc`) as in the Ergodic Theorem it is used for.

13. **Assumption 2.5, p. 110**: the m.d.s. condition is taken with respect to some filtration to
    which `gᵢ` is adapted (the own past qualifies); Billingsley's CLT (F5) needs nothing more.
    `ols_asymp_normal` proves Proposition 2.1(b) without the nonsingularity of `S`, which is used
    only for the test statistics; this is what Analytical Exercise 3 (Assumption 2.5′) needs.

14. **Non-vacuity.** Assumptions 2.1–2.7 are jointly satisfiable: the regression of i.i.d.
    `N(0, 1)` observations on a constant satisfies all of them (`inst_assumptions`); a vector
    i.i.d. mean-zero sequence is an m.d.s. with respect to its own past (`inst_mdsVec_of_iid`).

## Second pass: further corrections and departures

15. **(2.10.20), p. 147 — needs `Iₚ − Φ` nonsingular.** The modified Box–Pierce statistic
    `n ρ̂'(Iₚ − Φ̂)⁻¹ρ̂` is asymptotically `χ²(p)` only if `Iₚ − Φ` is nonsingular, which the book
    does not state and which can fail under the hypotheses of Proposition 2.10: if a regressor is
    the lagged error `εₜ₋ⱼ` (`j ≤ p`), the `j`-th row of `Φ` is the `j`-th unit vector and
    `det(Iₚ − Φ) = 0` (`modq_phi_singular`); the regression of `yₜ = εₜ` on `xₜ = εₜ₋₁` with
    i.i.d. `N(0, 1)` errors satisfies all the hypotheses and has `Φ = 1` for `p = 1`
    (`modq_phi_singular_instance`). Then `√n ρ̂₁ →p 0` and the limit in (2.10.17) is degenerate.
    `eq_2_10_20` assumes `det(Iₚ − Φ) ≠ 0`.

16. **Proposition 2.10, p. 146.** The conditioning sets of (2.10.15)–(2.10.16) are formalised by a
    filtration `ℱ` with `xₜ` `ℱ t`-measurable and `εₜ` `ℱ (t+1)`-measurable (`ModQHyp`), which
    contains the book's information `(εₜ₋₁, εₜ₋₂, …, xₜ, xₜ₋₁, …)`. As in the book no fourth
    moments are assumed (the moments in (2.B.2) are finite by `modq_mul_condExp`), and
    Assumptions 2.3 and 2.5 are derived (`modq_assumption25`). The residuals of (2.10.8) are those
    of the OLS fit on the first `n` observations (`modqRes`).

17. **Analytical Exercise 5, p. 169.** The identity
    `SSR_R − SSR_U = (√nḡ)'S_xx⁻¹R'(RS_xx⁻¹R')⁻¹RS_xx⁻¹(√nḡ)` holds when `S_xx` is nonsingular;
    it is proved on that event (`exercise_2_5_identity`), whose probability tends to one
    (`exercise_2_5_event`); the limit `χ²(#r)` follows (`exercise_2_5`).

18. **Analytical Exercise 6, p. 170.** The "appropriate assumptions" of (a) are made explicit:
    (2.8.1) at every date, `E(ηᵢ²) < ∞`, `E‖zᵢ‖² < ∞` and `E(zᵢzᵢ')` nonsingular
    (`exercise_2_6_a`). Parts (c)–(d) are proved for any number of regressors (the book takes
    `K = 1`), assuming `E(xᵢₐεᵢzᵢ꜀) = 0` (the hint's consequence of `E(εᵢ | xᵢ) = 0`) and
    `E|xᵢₐxᵢᵦzᵢ꜀| < ∞` (`exercise_2_6_d`).

19. **Analytical Exercise 7, p. 170.** Proved along the book's route — the finite-sample
    inequality (∗) (F1 `loewner_ols_gls`) divided by `n`, and probability limits, which preserve
    positive semidefiniteness (`exb_psd_of_plim`) — with the weights `vᵢ = v(xᵢ) > 0` and the
    moments `E(xᵢxᵢ'/vᵢ)` (nonsingular) and `E(vᵢxᵢxᵢ')` finite (`exercise_2_7`); under (2.8.1)
    `E(vᵢxᵢxᵢ') = S` (`exercise_2_7_S`). The step `Avar(β̂(V̂)) = Avar(β̂(V))` rests on the
    unformalised estimated-`α` result (§2.8 (a)).

20. **(2.4.4)–(2.4.6) and the noncentral `χ²`, p. 121.** The Pitman drift is a sequence of data
    generating processes; the results are formalised in the form the text uses them: if
    `tₖ →d N(μ, 1)` the power converges to `Prob(|x| > c)` (`eq_2_4_6`), and if
    `√n(Rb − r) →d N(δ, Q)` with `Qₙ →p Q` the Wald statistic converges to `χ²(#r, δ'Q⁻¹δ)`
    (`eq_2_4_wald_local`).

21. **Review Question 2.12.2, p. 164.** The `t`-values are asymptotically
    `N(0, (Q⁻¹VQ⁻¹)ⱼⱼ/(σ²(Q⁻¹)ⱼⱼ))` given `s² →p σ² > 0` (`review_2_12_2_t`); the question does not
    say how `s²` behaves for a general stationary error, so this is assumed.

22. **Example 2.4, p. 101.** The first pass cited F5's `stat_not_cos` for the non-stationarity;
    that lemma concerns the deterministic series `cos(θt)` (Hansen's Example 14.6). The random
    series of Example 2.4 is shown not strictly stationary here: `z₂ = 2z₁² − 1` always, while
    `z₃ = 2z₂² − 1` fails with positive probability (`example_2_4_not_stationary`).
