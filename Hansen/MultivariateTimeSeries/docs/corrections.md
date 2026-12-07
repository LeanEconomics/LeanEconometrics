# Corrections and departures: Hansen Chapter 15, Multivariate Time Series

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 15.
Lean names are relative to `Hansen.MultivariateTimeSeries`; "F5" is
`Econometrics.ErgodicStationary`, "HAN14" is `Hansen.TimeSeries`. Every book item is located in
the [source map](source-map.md). All printed errors below were checked on the page images
(pp. 515, 516, 527, 528, 538, 539, 543, 544, 545, 546).

## Printed errors

1. **§15.4, p. 515 (illustration of Theorem 15.5).** `Θ_3 = A_1Θ_2 + A_2Θ_2 + A_2Θ_0` should read
   `A_1Θ_2 + A_2Θ_1 + A_3Θ_0` (already F5's correction 27). Correct value `ma_coef_three`;
   counterexample `ma_coef_three_printed_false`.
2. **§15.5, p. 516, and §15.27, p. 538: cumulative and long-run responses.** `CIRF(h) = Σ_{ℓ=1}^h Θ_ℓ`
   and `C = Σ_{ℓ=1}^∞ Θ_ℓ = Θ(1) = A(1)⁻¹` (and `C = Σ_{ℓ=1}^∞ Θ_ℓB`) must start at `ℓ = 0`
   (`Θ_0 = I`; the impact response is part of the cumulative response, and `Θ(1) = Σ_{ℓ≥0}Θ_ℓ`).
   With `ℓ = 1` the long-run sum is `A(1)⁻¹ − I`. Corrected: `cirf`, `cirf_response`,
   `cirf_levels`, `cirf_tendsto_longRun`; printed: `longRun_from_one`, `longRun_from_one_ne`.
   The levels claim for a VAR in differences (p. 516) also needs `ℓ = 0`.
3. **§15.19, p. 528.** `COIRF(h) = Σ_{ℓ=1}^h OIRF(ℓ)` likewise omits the impact response `B`:
   `coirf` (from `ℓ = 0`), `svar_coirf_eq`, `svar_coirf_from_one`, `svar_coirf_from_one_ne`.
4. **§15.18, p. 527.** `e_{3t} = b_{31}ε_{1t} + b_{31}ε_{2t} + b_{33}ε_{3t}`: the second coefficient
   is `b_{32}`. `svar_recursive_three`, `svar_recursive_three_printed_false`.
5. **§15.26, p. 538, Keating's example: "the system is identified if `a_31 ≠ 0`" is false.**
   With `a_31 = 1`, `a_41 = −1` two different parameter vectors
   `(a_23, a_31, a_32, a_41, a_42, a_43; σ²) = (0, 1, 0, −1, 0, 0; 1, 1, 1, 1)` and
   `(1, 1, −1, −1, −1/3, 1/3; 1, 3, 2, 2/3)` give the same `Σ`: with `a_41 = −1` nominal GDP
   `e_P + e_GDP` does not respond to `ε_AS`, so `ε_AS` is not a relevant instrument for the
   money-supply equation. Corrected: identified if `a_31 ≠ 0` **and** `a_41 ≠ −1` (with positive
   shock variances): `svar_keating_identified`; counterexample `svar_keating_printed_false`; for
   `a_31 = 0` also `svar_keating_a31_zero`.
6. **§15.27, p. 539.** `C = chol(A(1)⁻¹ΣA(1)⁻¹)` and `Ĉ = chol(Â(1)⁻¹Σ̂Â(1)⁻¹)` omit the transpose
   on the second factor (correct in (15.25)); without it the matrix need not be symmetric:
   `svar_lr_printed_false` (`Σ = I`, `A(1)⁻¹ = [[1,1],[0,1]]`). Corrected: `eq_15_25`,
   `svar_lr_exists`, `svar_lr_unique`, `svar_lr_B`.
7. **§15.27, p. 539.** `Σ_{ℓ=1}^∞ SIRF(h) = Ĉ` mixes the indices and must start at `h = 0`:
   `svar_sirf_sum`; the printed sum is `C − A(1)C`: `svar_sirf_from_one`, `svar_sirf_from_one_ne`.
8. **§15.30, p. 543.** For `Λ(L)` with `ℓ` lags the stacked loading is `(Λ_0, …, Λ_ℓ)` (not
   `(Λ_1, …, Λ_ℓ)`) and `H` is `k × r(ℓ + 1)`: `eq_15_35`, `eq_15_36`.
9. **§15.31, p. 544, proof of Theorem 15.6.** For a Jordan block of size two the coefficient of
   `u_{2i,t−ℓ}` is printed `ℓλ_i^ℓ`; it is `ℓλ_i^{ℓ−1}` (the `(1,2)` entry of `J_i^ℓ` displayed just
   above). The formal proof does not use the Jordan form (see departure D3).
10. **§15.31, p. 544, proof of Theorem 15.8.** "regress `Y_{1t}` on `Y_{2t}, …, Y_{pt}`" means
    `Y_{2t}, …, Y_{mt}`. Proof as formalised: `theorem_15_8`.
11. **§15.31, p. 545, proof of Theorem 15.12.** After the first substitution the coefficient of
    `Y_{t+h−p−1}` is printed `A_pA_p`; it is `A_1A_p`: `pred_two_last`, `pred_two`,
    counterexample `pred_two_printed_false`. The errors `e_t`, `A_1e_{t−1}` should be `e_{t+h}`,
    `A_1e_{t+h−1}` (the first display on p. 544 likewise has `e_t` for `e_{t+h}`); the timing is
    `theorem_15_12`.
12. **(15.10) and (15.11), pp. 520–521.** `I_n ⊗ X'X` should be `I_m ⊗ X'X`: `asyVrobust`,
    `asyVNW`, `asy_vrobust_eq`.
13. **Theorem 15.13, p. 524.** `Ω` is written with the residuals `û_t`; the population errors
    `u_t` are meant (Theorem 15.13 itself is not formalised, see the source map).
14. **Exercise 15.12(a), p. 546.** The covariance matrix is printed with `σ_1²` in the `(2,2)`
    position; it is `σ_2²` (part (b) then sets `σ_1² = σ_2² = 1`). Corrected Cholesky factor
    `[[σ_1, 0], [ρσ_2, σ_2√(1−ρ²)]]`: `exercise_15_12_a`; the printed matrix is not the
    covariance matrix when `σ_1 ≠ σ_2`: `exercise_15_12_a_printed`.
15. **Exercise 15.1(b), p. 545 (imprecise).** The intended answer "not stationary" holds for
    causal solutions only: an explosive VAR has the non-causal stationary solution
    `−Σ_{ℓ≥1}A^{−ℓ}e_{t+ℓ}`. Proved: the matrix is not stable (`exercise_15_1_b`), and there is no
    covariance-stationary solution with `Y_{t−1}` uncorrelated with `e_t` when
    `var(e_1 + e_2) > 0` (`exercise_15_1_b_no_stationary_solution`).
16. Minor slips recorded without a theorem: p. 542 "`a_31` in (15.27)" should be (15.28) and
    "`α_31`" is `a_31`; p. 531 "variance of `ε_it`" should be `Y_it`; p. 542, alternative
    structure, `b_23ε_3t` in the first equation should be `b_13ε_3t`.

## Departures

- D1 (Theorem 15.1). The strict stationarity of `e_t` for strictly stationary `Y_t` is not
  formalised (it needs a measurable version of the `L²` projection; F5 correction 21).
- D2 (Theorems 15.6–15.7). Stability is used in the companion form (F5); Hansen's determinantal
  root condition is shown to imply it (`var_stable_of_roots`, through `var_companion_eigen`). The
  converse is not needed and not formalised.
- D3 (Theorem 15.6). Proved without the Jordan form (geometric decay of powers of a stable matrix
  and Theorem 15.4), which covers every block size, which Hansen leaves as "similar but more
  tedious".
- D4 (Theorems 15.8–15.9). `Σ` is defined from any coefficients whose errors are orthogonal to
  `X_t` (these exist in `L²` even if `Q` is singular); that they are the projection coefficients
  is a conclusion.
- D5 (Theorem 15.10). Formalised as a corollary of HAN11's `theorem_11_1` (Hayashi's
  multiple-equation GMM): stationarity and ergodicity of `Y_t` are assumed (they follow from
  Theorem 15.7 when `e_t` is stationary and ergodic, which Hansen leaves implicit);
  `E‖Y‖⁴ < ∞` is assumed in place of `E‖e‖⁴ < ∞`; `Ω` nonsingular is assumed (Hayashi's
  Assumption 4.5; Hansen does not state it).
- D6 (Theorem 15.11). Through HAN14's scalar mixing CLT the summability condition is
  `Σ α(ℓ)^{1/2−2/r} < ∞`, stronger than Hansen's `Σ α(ℓ)^{1−4/r} < ∞` (HAN14 corrections item 6);
  `Σ > 0` is assumed (for `Q > 0` via Theorem 15.8); ergodicity is derived from mixing; `Ω` may
  be singular.
- D8 (Hansen Chapter 14 completions, `TimeSeriesCompletions`). (a) Theorems 14.32 and 14.35
  (mixing part) use `Σ_ℓ α(ℓ)^{1/2−2/r} < ∞` in place of Hansen's `Σ_ℓ α(ℓ)^{1−4/r} < ∞` (stronger,
  as in D6: HAN14's scalar CLT applied with moment order `r/2` of `X_te_t`); ergodicity is a
  conclusion (mixing ⇒ ergodic), not a hypothesis. (b) **Theorem 14.32 as printed omits "not purely
  deterministic"**: a constant `Y_t` satisfies every printed hypothesis but `Q` is singular and `α`,
  `V` are undefined. The hypothesis of Theorem 14.29 (every projection error (14.18) nonzero) is
  added, giving `Q > 0` by Theorem 14.28. (c) `Ω` is `mcltLRV` of the score, `Σ_{j ∈ ℤ}Γ(j)`, which
  is Hansen's sum with `ℓ = −j` since the score has mean zero; it may be singular. (d) In Theorems
  14.30–14.31 Hansen's `ℱ_{t−1}` is a filtration on `ℤ` to which `e_t` is adapted (Hansen: `X_t` is
  part of `ℱ_{t−1}`); `E[e_t | ℱ_{t−1}] = 0` is used at every date `t ∈ ℤ`, for the orthogonality of
  `e_t` to the whole past of `Y` (non-determinism). Hansen's "E e_t² > 0" is stated at `t = 0`.
- D7 (Theorem 15.3, 15.2). The vector Wold decomposition is not formalised (the scalar Wold
  decomposition is not formalised in F5/HAN14 either); Theorem 15.3 is cited by Hansen to
  Meyer and Kreiss (2015).
