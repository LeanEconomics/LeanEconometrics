# Corrections and departures: Hayashi Chapter 6

Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), Chapter 6, pp. 365–444. Every
formula was read from the page images. Lean names are relative to `Hayashi.SerialCorrelation`;
"F5" is `Econometrics.ErgodicStationary` (`Foundations/ErgodicStationary`), whose corrections
cover §§6.1–6.3, 6.5 and the estimation of `S` in §6.6. Every book item is located in the
[source map](source-map.md).

## Printed errors

1. **p. 417, above (6.7.13): `C'C = V` should be `C'C = V⁻¹`.** The text calls `C` "the square
   root of `V⁻¹` (satisfying `C'C = V`)". The matrix (6.7.13) satisfies `CVC' = I`
   (`prw_CVCt`) and hence `C'C = V⁻¹` (`eq_6_7_13`), as stated correctly on p. 416. The printed
   `C'C = V` is false: for `n = 2`, `φ = 1/2`, `(C'C)₁₂ = −1/2` while `V₁₂ = 2/3`
   (`prw_CtC_ne_V`).
2. **Analytical Exercise 7, p. 435: the sign of the characteristic polynomial.** "The left-hand
   side of `|F − λI_p| = 0` is `λ^p − φ₁λ^{p−1} − ⋯ − φ_p`" holds only for even `p`; in general
   it is `(−1)^p(λ^p − φ₁λ^{p−1} − ⋯ − φ_p)`. Proved for `p = 2` (`exercise_6_7_b`, as asked in
   part (b)) and `p = 3` (`exercise_6_7_p3`, `|F − λI| = −(λ³ − φ₁λ² − φ₂λ − φ₃)`); the printed
   claim fails for `p = 3`, `φ = (0, 0, 1)`, `λ = 0` (`exercise_6_7_sign`). The root equation
   (14) is unaffected. (Recorded but not proved in F5, correction 22.)
3. **p. 374, after (6.1.20): `b = φ`** must be `b = |φ|`: proved in F5 (correction 12,
   `filt_ar1_geom`, `filt_ar1_b_neg`).

## Departures

4. **(6.4.6), p. 395: `lim_{n→∞} Prob(p̂ > p) > 0`.** The limit need not exist (the event
   involves the joint behaviour of all `t`-statistics of the sequential rule). Proved: if the
   last `t`-statistic of the `p_max`-lag regression is asymptotically `N(0, 1)`, then
   `P(p̂ > p) ≥ P(|Z| > c)/2 > 0` for all large `n`, i.e. `liminf P(p̂ > p) > 0`
   (`eq_6_4_6_over`); the first half, `lim P(p̂ < p) = 0`, is proved as printed from the
   consistency of the `t`-test (`eq_6_4_6_under`). The rule is modelled as a function of the
   `t`-statistics (`seqT`); the two hypotheses are exactly what Chapter 2 supplies
   (`prop_2_5_c_t`, `test_t_consistent`).
5. **Proposition 6.7, p. 394, and footnote 6.** The book cites Brockwell and Davis (1991,
   Proposition 5.1.1) for the nonsingularity of the autocovariance matrix; it is proved here
   (`toep_linearIndependent`, `toep_posDef_autocov`) in an abstract inner product space and
   applied to the centred `L²` classes. The rank condition is then obtained directly from the
   linear independence of `1, y_{t−1}, …, y_{t−p}` in `L²` (`arest_sigmaXX_posDef`), instead of
   via the block inverse of Review Question 6.4.1(b). The process is the almost-sure series of
   F5's `theorem_14_23`, and the regression observations are dated `t = 0, 1, …` with presample
   `y_{−1}, …, y_{−p}` (the book's `t = 1, …, n` shifted by one, immaterial under stationarity).
6. **White noise with `σ² > 0`.** Hayashi's white noise has `σ² > 0` (p. 365); F5's
   `IsWhiteNoise` does not, so `0 < autocov P ε 0` is a hypothesis where it matters
   (Proposition 6.7, `unit_root_not_covStat`). With `σ² = 0` and `c = 0` a constant process
   solves `y_t = y_{t−1} + ε_t`, so the claim of p. 378 needs it.
7. **(6.8.7), p. 422.** The ratio is asymptotically `N(0, 1)` only if the long-run variance
   `γ₀ + 2Σ_{j=1}^{4}γ_j` is positive; this is a hypothesis of `eq_6_8_7`. The forecast-error
   results are proved for a general horizon `h` (`h = 5` in §6.8, `h = 3` in Empirical
   Exercise 2(b)), with the information sets a monotone family of σ-algebras `I_t`.
8. **Assumption 3.5′, p. 406.** Gordin's condition is stated for a strictly stationary ergodic
   extension `G` of `g_t = x_tε_t` to `t ∈ ℤ` (the form of F5's `eq_6_5_8`). The Chapter 3
   results carry over (`prop_6_6_normal`, `prop_6_6_J`) through Chapter 3 restated with the CLT
   `√nḡ →d N(0, S)` as hypothesis (`gmms_normal_of_clt`, `gmms_J_of_clt`, `gmms_C_of_clt`);
   positive semidefiniteness of `S = Σ Γ_j` is proved (`gmms_lrv_posSemidef`). Joint
   non-vacuity: `y_t = u_t` on a constant with MA(1) errors `u_t = e_t + e_{t−1}/2`
   (`gmminst_assumptions`: `Γ₁ = 1/2`, `S = 9/4`). The `LR` statistic is not restated.
9. **(6.4.9)–(6.4.10), pp. 397–398.** Proved as corollaries of Chapter 4's multivariate
   regression results (`mvr_ols`, `eq_4_5_22`) for the VAR regressors (`varRegressors`), under
   Chapter 4's Assumptions 4.5 and 4.7. That a stable VAR with i.i.d. errors satisfies these
   assumptions (the vector analogue of `arest_olsAssumptions`) is not formalised; F5 has the
   VAR's covariance-stationary MA(∞) representation (`var_stationary`) but not its strict
   stationarity and ergodicity.
10. **Review Question 6.4.1(b), p. 400.** The inverse formula was checked by hand and is
    correct. In Lean: `|E(x_tx_t')| = |V|` (Schur complement, `review_6_4_1_b_det`), so
    `E(x_tx_t')` is nonsingular iff `V` is, and the null-vector argument
    (`review_6_4_1_b_null`); the explicit inverse is not restated.
11. **Review Question 6.5.4, p. 406.** Proved for square filters `H₀, H₁` (`review_6_5_4`: the
    summation identity for the filtered autocovariances); the autocovariance formula of the
    filtered vector process is F5's `vlin_inner_vecFilt_gen`.
12. **(6.7.12), p. 416.** The failure of the GLS orthogonality condition is exhibited with a
    degenerate (Dirac) distribution (`hgmm_gls_inconsistent`), which satisfies the
    orthogonality conditions `E(z_tε_t) = 0` and has `E(z̃₂ε̃₂) = −φ ≠ 0`.
13. **Review Question 6.6.1.** Stated as: every GMM estimator with a nonsingular weighting
    matrix equals `S_xz⁻¹s_xy` when `x_t = z_t` (`review_6_6_1`).

17. **Proposition 6.6 and (6.2.21)–(6.2.22), p. 385.** Proved on the unit circle `|z| = 1`,
    where the series converge absolutely (`prop_6_6`); (6.2.22) is stated without division,
    `g_Y(z)φ(z)φ(z⁻¹) = σ²θ(z)θ(z⁻¹)` (`eq_6_2_22`). The vector forms (6.3.11)–(6.3.17) and
    (6.3.10) are not formalised.
18. **(6.2.4), p. 377.** Proved by reversing time: `z_s = y_{−s}` is an AR(1) with coefficient
    `φ⁻¹` driven by the white noise `η_s = −φ⁻¹ε_{1−s}` (`eq_6_2_3`), so F5's Proposition 6.4
    gives existence and uniqueness (`eq_6_2_4`).

## Survey items checked

14. Claim (1), p. 397 (`p̂_BIC ≤ p̂_AIC` for any sample once `n ≥ p_max + 8` with the fixed
    sample): correct, because `log 8 > 2` (`lagsel_log_eight`, `claim_6_4_1`); it holds for any
    criterion `f + Cπ` with strictly increasing `π` (`lagsel_argmin_mono`) and for the VAR
    criterion (6.4.12) (`claim_6_4_1_var`).
15. (6.4.4) (`det E(x_tx_t') = γ₀`, `eq_6_4_4`), Review Question 6.4.1(a)
    (`Avar(φ̂) = σ²/γ₀ = 1 − φ²`, `review_6_4_1_a`), Review Question 6.5.3
    (`Avar(ȳ) = γ₀(1 + φ)/(1 − φ)`, `review_6_5_3`), Review Question 6.7.5 (both asymptotic
    variances, `review_6_7_5_ols`, `review_6_7_5_gls`), (6.7.5)–(6.7.10) and (6.8.5)–(6.8.10):
    correct as printed.
16. Review Question 6.2.5's answer (`j = 3` for ARMA(1, 2)) is correct: the recursion holds from
    `j ≥ max(p, q + 1)` (`review_6_2_5`, `review_6_2_5_cases`).
