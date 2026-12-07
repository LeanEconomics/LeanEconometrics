# Corrections and departures: Hansen Chapter 16, Non-Stationary Time Series

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 16.
Lean names are relative to `Hansen.NonStationaryTimeSeries`; "HAY9"/"HAY10" are
`Hayashi.UnitRoots`/`Hayashi.Cointegration`, "HAN11" is `Hansen.MultivariateRegression`, "MT" is
Meyn–Tweedie's `LimitTheorems`. Every book item is located in the [source map](source-map.md).
The p. 567 error was checked on the page image.

## Printed errors

1. **Definition 16.1, p. 551 (imprecision).** The definition lists `B(0) = 0`,
   `B(r) ∼ N(0, rΣ)` and "for any `r_1 ≤ r_2`, `B(r_1)` and `B(r_2) − B(r_1)` are independent";
   it omits almost-sure continuity of the paths (stated only afterwards, as a property) and
   asks independence for a single pair of increments rather than for all finitely many
   increments over disjoint intervals; both are part of the definition of a Brownian motion.
   The formalisation does not use the printed definition: `B = σW` with `W` the identity process
   under MT's `wienerMeasure` (Lévy–Ciesielski), and the printed properties are proved for it:
   `def_16_1_zero`, `def_16_1_law`, `def_16_1_increment` (with MT's
   `indepFun_brownian_increment` for independence of increments), `def_16_1_continuous`.
2. **§16.7, p. 557: the demeaned process.** `Z_n*(r) = Z_n(r) − Z_n(1)` should read
   `Z_n(r) − ∫₀¹Z_n` (the sample mean is `n^{1/2}∫Z_n`, and the limit printed on the same page,
   `B(r) − ∫B`, is the correct one). Corrected: `theorem_16_5_1`.
3. **Theorem 16.14, Case 2, p. 567 (checked on the page image).** The fitted-intercept process is
   printed `U(r) = W(r) − r∫₀¹W`; it must be the demeaned `W(r) − ∫₀¹W` (Hansen's own `W*` of
   Theorem 16.11). For the path `W(r) = r` the printed `U(0) = 0` while the demeaned path is
   `−1/2` at `0`, and the stochastic integrals differ, `∫U dW = −1/4` against `∫W* dW = −1/2`.
   Corrected: `theorem_16_14_case2` (HAY9 `prop_9_7`); counterexample
   `theorem_16_14_case2_printed_false` (`dfh_printedU`, `dfh_printedU_int`).
4. **§16.13, p. 568: the p-value example (numeric slip).** For "ADF = −3.0 with a fitted
   intercept" the text interpolates between −3.13 (10%) and −2.94 (15%), which are the critical
   values of the *Trend* column of Table 16.1, not the Intercept column. The interpolation itself
   is right: `[0.10(3.0 − 2.94) + 0.15(3.13 − 3.0)]/(3.13 − 2.94) ∈ [0.134, 0.135)`
   (`dfh_pvalue_adf`). With the Intercept column (3%: −3.06, 4%: −2.95) the p-value is about 3.5%
   (`dfh_pvalue_adf_intercept`).
5. **Theorem 16.15, KPSS2, p. 571.** The second-level bridge is printed
   `V₂(r) = W(r) − (∫₀^rX)'(∫XX')'∫X dW`; the middle factor must be the inverse `(∫XX')⁻¹`.
   With the transpose the process does not vanish at `r = 1` (at the path `W(r) = r` it equals
   `−7/12`), whereas the limit of the residual partial sums must, since `R_n = 0`. Corrected:
   `kpssV2`, `kpss_V2_eq`, `kpss_V2_one`, `theorem_16_15_2`; counterexample
   `kpss_V2_printed_false`.
6. **Theorem 16.15, p. 571 (imprecision in the hypotheses).** "If `Y_t` follows Assumption 16.1"
   must mean that the deviation `u_t = Y_t − µ` (or the detrended `u_t`) is the linear process
   whose partial sums obey the FCLT, not that `ΔY_t` satisfies Assumption 16.1; and the theorem
   omits the conditions on the Newey–West lag `M` (`M → ∞` at a suitable rate) under which
   `ω̂² →p ω²`. In `theorem_16_15_1` and `theorem_16_15_2` the FCLT for the partial sums of `u_t`
   and `ω̂² →p λ²` are hypotheses; they are discharged for a strictly stationary ergodic
   martingale difference `u_t` in `theorem_16_15_1_lm` (with `ω̂² = n⁻¹Σê²`, the LM statistic
   of p. 570) and `theorem_16_15_2_mds` (with the infeasible `ω̃² = σ²`). Consistency of the
   Newey–West estimator is not formalised.
7. **Theorem 16.17, part 3, p. 580: sign of `A(1)`.** The statement gives
   `A(1) = −η⊥(β'Θ*(1)η⊥)⁻¹β'`, but the proof (p. 596) computes
   `A(1) = H_ηD(1)⁻¹[β'; 0] = +η⊥(β'Θ*(1)η⊥)⁻¹β' = −αβ'` with part 4's
   `α = −η⊥(β'Θ*(1)η⊥)⁻¹`; the two differ whenever `A(1) ≠ 0`. Corrected:
   `theorem_16_17_part3`; counterexample `theorem_16_17_part3_printed_false` (in
   `coi_part3_instance`).
8. **Theorem 16.21, p. 586: the maximised log likelihood.** The printed `ℓ_n(r)` has the constant
   `(m/2)(n log(2π) − 1)`, repeating the misprint of Theorem 11.7 (HAN11
   `theorem_11_7_printed_const_false`); the correct constant is `−(nm/2)(log(2π) + 1)`. It also
   writes `−(n/2) det(Û₀'Û₀/n)` for `−(n/2) log det(Û₀'Û₀/n)`; the two differ by more than a
   constant. Corrected: `theorem_16_21_loglik`; counterexamples
   `theorem_16_21_printed_const_false`, `theorem_16_21_printed_det_false`.
9. **Proof of Theorem 16.17, part 3, p. 595: the relation between `D(z)` and `Θ(z)`.** The printed
   `D(z) = diag(1 − z, 1)H'Θ(z)H_η` is false; the correct relation (with `[β, β⊥]` orthonormal
   and `Θ(z) = β⊥η' + Θ*(z)(1 − z)`) is `diag((1 − z)I_r, I_{m−r})D(z) = H'Θ(z)H_η`. Corrected:
   `coi_part3_Dz`; counterexample `coi_part3_Dz_printed_false` (`β = η⊥ = (1, 0)'`,
   `β⊥ = η = η̄ = (0, 1)'`, `Θ*(z) = I₂`, `z = 1/2`: the `(1, 1)` entries are `1` and `1/4`).
10. **Proof of Theorem 16.17, part 5, p. 596: sign of the intercept.** The proof ends
    "`a = η⊥(β'Θ*(1)η⊥)⁻¹µ = αµ`", but with `α = −η⊥(β'Θ*(1)η⊥)⁻¹` (part 4) the intercept is
    `a = −αµ`. The conclusion that `a` lies in the column space of `α` (so (16.20) holds with
    `−µ` in place of `µ`) is unaffected. Corrected: `theorem_16_17_part5`; counterexample
    `theorem_16_17_part5_printed_false`.
11. **Minor slips, pp. 596–597 (no theorem).** In the proof of part 4 of Theorem 16.17 the
    Beveridge–Nelson coefficients of `A(z)` are printed `A*_k = Σ_{j=0}^∞ A_{j+k}`; by (16.4)
    they are `A*_k = −Σ_{j>k}A_j` (sign and starting index); `theorem_16_17_part4` uses the
    factorisation `A(z) = A(1) + A*(z)(1 − z)` directly. In the proof of Theorem 16.18 the
    top-left block of `D(z)`, printed `ᾱ'Γ*(z)β(1 − z) − I_m` (checked on the page image), is
    `r × r`: with `ᾱ = α(α'α)^{−1/2}` it is `ᾱ'Γ*(z)β(1 − z) − (α'α)^{1/2}z` (the term comes from
    `−ᾱ'αβ'Y_{t−1} = −(α'α)^{1/2}Z_{t−1}`), so `D(1)` has top-left block `−(α'α)^{1/2}`, not `−I_m`;
    it is still nonsingular, so the argument survives. Likewise `D(z) = H'A(z)[β, β⊥(1 − z)]`
    should read `H'A(z)[β, β⊥] = D(z) diag(I_r, (1 − z)I_{m−r})`. Theorem 16.18 is proved by a
    different route
    (`theorem_16_18`, D6).
12. **Exercise 16.8, p. 599 (the exercise's point, not a misprint).** The asserted "t-statistic
    for testing `α = 1` is 2" has the wrong sign: `(0.9 − 1)/0.05 = −2`; and the comparison must
    be with the Dickey–Fuller critical values of Table 16.1, where it rejects at 5% only without
    an intercept (`−2 < −1.94`), not with an intercept (`−2 > −2.86`) or trend (`−2 > −3.41`):
    `exercise_16_8`.

## Departures

- D1 (scalar and vector). The functional CLT in `C([0,1], ℝ^m)` is proved (`VectorFCLT`:
  `theorem_16_1_vec`, `theorem_16_3_vec`), together with vector Brownian motion (Definition 16.1,
  `VectorPaths`), the vector stochastic integral `∫W dW'` (`VectorStochInt`), the vector basic
  application of Theorem 16.6 (`theorem_16_6_vec`), Theorem 16.16 for `p = 1`
  (`theorem_16_16_p1`) and Theorem 16.22 for `r = 0` in trace form (`theorem_16_22_trace`).
  The other results remain scalar: the vector cases of Theorems 16.5, 16.7 and 16.12, Theorem
  16.16 with lagged differences, Theorems 16.19, 16.20 and the general 16.22 (`r > 0`, Trend
  Models 2–4) are not formalised (see the source map). A vector path is represented by its `m`
  coordinate paths in `ι → C([0,1], ℝ)` (the product of the uniform metrics is equivalent to the
  uniform metric of `C([0,1], ℝ^m)`, so the topologies and Borel sets agree); the limit
  `B = Σ^{1/2}W` is `vfcLin A` under the product Wiener measure `vfcWiener ι` for any `A` with
  `AAᵀ = Σ` (its law depends only on `Σ`, `def_16_1_vec_unique`). The algebra (Beveridge–Nelson
  vector version, Granger representation, VECM, Johansen) is matrix-valued.
- D2 (polygonal paths). Hansen's step function `S_n(r) = n^{−1/2}S_{⌊nr⌋}` in `D[0,1]` is replaced
  by the polygonal path through `(k/n, S_k/√n)` in `C([0,1], ℝ)` (MT `polygonal`, as in HAY9).
  They agree at the grid points and differ uniformly by at most the largest normalised jump
  `n^{−1/2}max_t|e_t| = o_p(1)` (`psp_max_jump`), so the limits are the same; the standard
  Brownian motion is the identity process under MT's `wienerMeasure`.
- D3 (coefficient conditions). Hansen's (16.1) is used directly, as `IsBNSummable`; it is weaker
  than Hayashi's one-summability `Σj|θ_j| < ∞` (`bns_of_oneSummable`). Theorems 16.2 and 16.3
  (scalar) are proved under (16.1); results taken from HAY9/HAY10 keep one-summability
  (`theorem_16_2_vec`, `theorem_16_3_iid`, `theorem_16_7`, `theorem_16_13_rho`,
  `theorem_16_14_case1`, `theorem_16_14_case2`, `theorem_16_17_part2`).
- D4 (MDS versus i.i.d.). Theorems 16.1, 16.3, 16.5 (random-walk case), 16.6, 16.9–16.12 (instance),
  16.15 (instances), 16.22 (scalar) and the spurious-regression results assume a strictly
  stationary ergodic martingale difference sequence, as Hansen does. Theorems 16.7, 16.13 and 16.14
  are proved for linear processes in i.i.d. innovations (HAY9 `prop_9_2`, `prop_9_6`,
  `prop_9_7`): Hansen assumes the mixing conditions of Theorem 16.4 for 16.7 and a stationary MDS
  for 16.13–16.14.
- D5 (Definition 16.5). Cointegration is defined through the linear-process characterisation
  used in the proof of Theorem 16.17 (`coi_IsCoint`: for `ΔY_t = θ + Θ(L)e_t`, `β'Θ(1) = 0`,
  `β'θ = 0` and `β⊥'Θ(1)` of full row rank `m − r`), not by "`β'Y_t` and `β⊥'ΔY_t` are I(0)".
- D6 (Theorem 16.18). Proved for the finite-order VECM (16.23) from HAY10's `granger_var`
  (`Φ(1) = −αβ'`), not for the VAR(∞) of the statement and not by Hansen's `D(z)` argument.
- D7 (Theorem 16.17, parts 3–4). The partitioned-inverse algebra (`A(1) = −αβ'`) and the
  lag-polynomial identity are proved; the inversion of `D(L)` as an infinite-order lag series
  (VMA → VAR(∞)), the root conditions, and the absolute summability of `Γ(L)` are not formalised;
  the error-correction form is proved for a finite-order VAR (`theorem_16_17_part4_vecm`). `η̄` is
  any matrix with `η'η̄` nonsingular (the book's `η(η'η)^{−1/2}`).
- D8 (spurious regression). The two innovation sequences are independent unit-variance strictly
  stationary ergodic martingale difference sequences (Hansen: `(e_1t, e_2t)` i.i.d. and mutually
  uncorrelated, read with the "two statistically independent series" of p. 573); the walks start
  at `Y_0 = X_0 = 0`; the classical t-ratio uses `σ̂² = n⁻¹Σê_t²`; that the t-limit is a.s.
  nonzero is not formalised, so divergence is proved in the form of `spr_t_diverge`.
- D9 (variance divisors). The Dickey–Fuller t-ratios are proved with Hansen's `σ̂² = n⁻¹Σê²`
  (`theorem_16_10`, `theorem_16_11_t_mu`, `theorem_16_11_t_tau`) and with the degrees-of-freedom
  divisors of HAY9 (`theorem_16_10_dof`, `theorem_16_11_t_mu_dof`, `theorem_16_11_t_tau_dof`);
  the ADF t-ratios of Theorem 16.14 use HAY9's `s² = e'e/(T − K)`.
- D10 (indexing and initial values). Samples are indexed from `0` (`S_t = e_0 + ⋯ + e_{t−1}`,
  statistics over `t = 0, …, n − 1`; Hansen mixes `t = 1, …, n` and `t = 0, …, n − 1`). The
  initial value `Y_0` is arbitrary (measurable, a.s. finite) in `PartialSums`, `Trends` and
  `DickeyFuller` (Hansen often sets `Y_0 = 0`); the trend regressor is `X_t = (1, t)`,
  `t = 0, …, n − 1` (HAY9 `detrendSeq`, the same span as Hansen's).
- D11 (stochastic integrals). Definition 16.4 is scalar, with integrand a path functional (every
  integral Hansen needs, `∫W dW`, `∫W* dW`, `∫W** dW`, is of this form); Theorem 16.6 is proved
  only for its basic application `X_n = S_n` (`theorem_16_6`, `theorem_16_6_joint`, and the vector
  `theorem_16_6_vec`), not in the Kurtz–Protter generality. In the vector case the off-diagonal
  entries of `∫W dW'` are defined as limits of the Riemann sums along the dyadic partitions
  `N = 2^j` (almost sure and in probability, `vsi_ito_dyadic`); the diagonal entries are Itô's
  `½(W_a(1)² − 1)` along all `N` (Theorem 16.8).
- D12 (Theorem 16.12). Scalar `X_t` with polygonal `X_n` and a scalar normalisation `d_n` (Hansen's
  `D_n⁻¹X_t` is a vector); the sum runs over `t = 0, …, n − 1`.
- D13 (Theorems 16.13–16.14 lag indexing). Hansen's `a(z)` of order `p − 1` in `a(L)ΔY_t = e_t` is
  HAY9's `1 − ζ_1z − ⋯ − ζ_pz^p` with `p` lagged differences; only the unit-root coefficient of
  (16.8) is formalised.
- D14 (Theorem 16.21). The Frisch–Waugh–Lovell concentration on the lagged differences and the
  intercept is not restated (as in HAN11); the book's normalisation `β'(Û₁'Û₁/n)β = I_r`
  corresponds to HAN11's `G'Û₁'Û₁G = I_r` under `β = √nG` (`joh_normalisation`).
- D15 (Theorem 16.22). `r = 0`, Trend Model 1, no lagged differences: for `m = 1` the LR
  statistic itself (`theorem_16_22_scalar`, limit `(∫W dW)²/∫W²`); for general `m` the trace
  statistic `n tr(S₀₀⁻¹S₀₁S₁₁⁻¹S₁₀) = n Σ_j λ̂_j` (`theorem_16_22_trace`), which is
  `LR(0) = −n Σ_j log(1 − λ̂_j)` to first order (Hansen's sketch `−n log(1 − λ) ≃ nλ`,
  `joh_log_approx`); the remainder `LR(0) − n Σ λ̂_j → 0` is not formalised for `m > 1`.
- D16 (exercises). In Exercise 16.3 the innovation `e_t` is a strictly stationary ergodic
  martingale difference sequence and `u_t` any strictly stationary square-integrable process
  (Hansen: `(e_t, u_t) ∼ I(0)`), so the limit is `σW`; in Exercise 16.4 "i.i.d." is replaced by
  strictly stationary white noise (implied by i.i.d. with mean zero and finite variance; Gaussian
  instance `ex16_gaussian_wn`); Exercise 16.1(c) is proved for each fixed `r > 0`.
- D17 (Definition 16.3). `trdIsFullRankI0` is stated but not used by any later result, and has no
  instance.
- D18 (vector moment conditions). The vector theorems assume only second moments and a vector
  martingale difference sequence (each coordinate an m.d.s. for a common filtration), strictly
  stationary and ergodic. Theorem 16.16 assumes `E‖e_t‖⁴ < ∞`, which is not needed for the
  coefficient limit proved here; `Σ > 0` enters as `det A ≠ 0`.
- D19 (Theorem 16.16). Proved for `p = 1` (no lagged differences, `D(L) = I`): `nÂ ⇒
  (∫dB B')(∫BB')⁻¹ = A(∫dW W')(∫WW')⁻¹A⁻¹`; Hansen's `Σ^{1/2}(…)Σ^{−1/2}` is the case
  `A = Σ^{1/2}`. The joint limit with `√n(D̂ − D)` (lagged differences) is not formalised.
- D20 (proof of Theorem 16.1). Hansen proves tightness by asymptotic equicontinuity (p. 592); the
  vector proof uses coordinatewise tightness (Meyn–Tweedie's martingale block condition), the
  martingale-array CLT for the linear fidis, and Prokhorov's theorem. The vector Theorem 16.6 is
  proved by Billingsley's approximation theorem (`vsl_tendstoInDistribution_of_approx`) with
  dyadic Riemann sums; the almost sure invertibility of `∫WW'` needed for Theorems 16.16 and 16.22
  is proved in `VectorGram` (`vgr_ae_det_ne_zero`).
