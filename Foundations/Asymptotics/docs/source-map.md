# Source map: F4 Asymptotics

Shared infrastructure for Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022;
manuscript pages) and Fumio Hayashi, *Econometrics* (Princeton University Press, 2000). F4 is not
a book chapter: it proves the large-sample theory that the chapter projects import (Hansen Ch 6
and Ch 7 onwards, Hayashi Ch 2 onwards), and the chapters state their own numbered results as
corollaries. The rows below list every item of Hansen Ch 1 (Definitions 1.1–1.2), Hansen Ch 6,
Hayashi §2.1 (pp. 88–97, with Analytical Exercises 1–2, p. 168), Hayashi's Appendix 2.A (p. 165)
and the Lindeberg–Feller parts of Hayashi §2.12 (pp. 160–162), with the theorem that proves it.
Hayashi's formulas were read from the page images. Lean names are relative to
`Econometrics.Asymptotics`; modules are in `EMFAsymptotics/`. Departures and printed errors are
in [corrections](corrections.md).

Dependencies: Mathlib v4.34.0 (`TendstoInMeasure`, `TendstoInDistribution` with Slutsky's
`add_of_tendstoInMeasure_const` and `tendstoInDistribution_of_tendstoInMeasure_sub`, the
portmanteau theorem, `strong_law_ae`, `strong_law_Lp`, the scalar CLT
`tendstoInDistribution_inv_sqrt_mul_sum_sub`, Cramér–Wold
`tendstoInDistribution_iff_tendstoInDistribution_inner` and
`charFun_map_eq_charFun_map_inner_one`, Lévy's continuity theorem
`TendstoInDistribution.of_tendsto_charFun`, `iIndepFun.charFun_map_fun_sum_eq_prod`,
`multivariateGaussian`, `cdf`, Prokhorov's `isCompact_closure_of_isTightMeasureSet`,
`Measure.infinitePi`, `iIndepFun_infinitePi`); DynamicProgramming `StructuralEstimation` (Miao Ch
12: `gm_tendstoInMeasure_comp`, `gm_tendstoInMeasure_prod`, `gm_tight_of_tendstoInDistribution`);
DynamicProgramming `LimitTheorems` (`eventually_le_mul_of_tendsto_average`, for Hayashi
Appendix 2.A); `EMFMatrixAlgebra` (the symmetric square root `psdSqrt`,
`loewner_sqrt_transpose`, `loewner_sqrt_mul_self`, `loewner_sqrt_det_ne_zero` and the Rayleigh
bound `extrema_quad_bounds`, for Hansen Theorem 6.4). The declared dependencies
`EMFInequalities` and `EMFSamplingDistributions` are not used. Miao's `lemma_12_1_1_iid` (the
`Fin q` case of the iid CLT) is not used because Theorem 6.3 is proved for any finite index type.

The Lindeberg–Feller theorem is proved directly from characteristic functions
(`lindeberg_clt`). LimitTheorems' martingale CLTs (`martingale_clt`,
`martingale_array_clt`, `martingale_fclt_lindeberg_one`) do not specialise to independent
triangular arrays: they need one filtration shared by all rows and almost sure convergence of
`Σₖ Xₙₖ²` (or of conditional variances), while the Lindeberg condition gives only convergence in
probability, and rows of an array need not be defined on a common filtration.

## The task's pass-1 list (proposal §2.1, row F4)

| Item | Claim | Lean |
| --- | --- | --- |
| 1 | `RandomSample`: measurable, mutually independent, identically distributed sequence | `RandomSample`, `RandomSample.isSampleFrom`, `RandomSample.pairwise_indep`, `RandomSample.map_eq` |
| 1 | proved instance (non-vacuity): coordinates of `∏ μ` for any law `μ` | `randomSample_coord`, `randomSample_exists` |
| 1 | sample means; functions of a random sample are a random sample | `sampleMean`, `randomSample_measurable_sampleMean`, `RandomSample.comp` |
| 2 | convergence in probability of vectors/matrices iff componentwise | `modes_tendstoInMeasure_pi_iff`, `modes_tendstoInMeasure_euclidean_iff`, `modes_tendstoInMeasure_matrix_iff`, `cmt_plimMat_iff` |
| 2 | a.s. ⇒ p ⇒ d; `Lʳ` ⇒ p | `lemma_2_2_b`, `modes_tendstoInDistribution_of_tendstoInMeasure`, `modes_tendstoInMeasure_of_eLpNorm`, `lemma_2_2_a` |
| 2 | quadratic-mean criteria (Hayashi RQ 2.1.2) | `modes_tendstoMS_iff_norm_sq`, `modes_tendstoInMeasure_iff_norm_sq_gt` |
| 2 | in distribution to a constant ⇔ in probability | `lemma_2_2_c`, `modes_tendstoInMeasure_of_tendstoInDistribution_const` |
| 3 | WLLN/SLLN for vectors | `theorem_6_1`, `theorem_6_2`, `lln_slln`, `lln_Lp` |
| 3 | matrices; `n⁻¹ ∑ XᵢXᵢ' → E[XX']`, `n⁻¹ ∑ XᵢYᵢ' → E[XY']` | `sampleMeanMat`, `lln_matrix`, `lln_second_moment`, `lln_cross_moment` |
| 4 | iid multivariate CLT, singular `V` allowed | `theorem_6_3`, `theorem_6_3_hasLaw`, `covMat`, `clt_covMat_posSemidef` |
| 5 | CMT in probability at a point of continuity | `theorem_6_6`, `theorem_6_6_pair`, `cmt_plimMat_comp`, `cmt_plimMat_comp₂` |
| 5 | CMT in distribution, `P[Z ∈ D_g] = 0` | `theorem_6_7` |
| 5 | plim of inverses at an invertible limit | `cmt_continuousAt_matrix_inv`, `cmt_plimMat_inv` |
| 6 | `Aₙ →p A`, `Zₙ →d Z ⇒ AₙZₙ →d AZ` | `lemma_2_4_c`, `lemma_2_4_c_gaussian` |
| 6 | `Zₙ + aₙ →d Z + a` | `lemma_2_4_a`, `eq_2_1_7` |
| 6 | `Zₙ'WₙZₙ →d Z'WZ` | `slutsky_quadForm`, `lemma_2_4_d` |
| 7 | `o_p`, `O_p` (tightness) and the algebra | `Isop`, `IsOp`, `IsOpOne`, `stochorder_isOpOne_iff_limsup`, the `stochorder_*` rules below |
| 7 | Hansen Theorem 6.11; convergence in distribution ⇒ `O_p(1)` | `theorem_6_11`, `theorem_6_11_o`, `stochorder_isOpOne_of_tendstoInDistribution` |
| 8 | delta method with `HasFDerivAt` only | `theorem_6_8`, `theorem_6_8_gaussian`, `lemma_2_5`, `delta_method_real` |
| 8 | smooth function model | `theorem_6_9`, `theorem_6_10` |
| 9 | Theorem 6.12, Definition 6.4, Theorems 6.13–6.14 | `theorem_6_12`, `AsympUI`, `theorem_6_13`, `theorem_6_14_real`, `theorem_6_14` |
| 9 | Hayashi Lemma 2.1 corrected, with the counterexample | `lemma_2_1`, `lemma_2_1_printed_false` |

## The task's pass-2 list

| Item | Claim | Lean |
| --- | --- | --- |
| 1 | scalar Lindeberg–Feller CLT for triangular arrays (rows of any finite size, each row with its own probability measure) | `lindeberg_clt` (Taylor step `lindeberg_norm_charFun_sub_le`, `lindeberg_norm_exp_remainder_le`, product step `lindeberg_norm_prod_sub_prod_le`, `lindeberg_prod_bound`) |
| 1 | multivariate Lindeberg–Feller CLT (Cramér–Wold through characteristic functions), `Σₖ Vₙₖ → V` | `lindeberg_clt_vector_quad`, `lindeberg_clt_vector` |
| 1 | Hansen Theorem 6.4 in the book's form (`νₙ² = λ_min(Vₙ)`, (6.2), `Vₙ^{−1/2}`) | `theorem_6_4`, `lambdaMin`, `hclt_lambdaMin_mul_norm_sq_le` |
| 2 | Lyapunov ⇒ Lindeberg; Hansen Theorem 6.5 | `lindv_lindeberg_of_lyapunov`, `lyapunov_clt_vector`, `theorem_6_5` |
| 3 | Hansen Theorem 6.15 and its use pattern | `theorem_6_15`, `theorem_6_15_randomSample`, `maxbound_isop` |
| 4 | cdf characterisation of `→d` for real variables (both directions) | `cdf_tendstoInDistribution_iff`, `cdf_tendsto_iff`, `cdf_tendsto_of_tendsto`, `cdf_isTight_of_tendsto` |
| 4 | the multivariate version: weak convergence ⇒ cdf convergence at continuity points | `cdf_tendsto_of_tendsto_euclidean`, `cdf_tendsto_of_tendstoInDistribution_euclidean` |
| 4 | the multivariate converse | not formalised (see "Not formalised" below) |
| 5 | weighted sums of i.i.d. errors with fixed weights (the Lindeberg–Feller step of Hayashi App. 2.A and (2.12.11)) | `fixreg_weighted_clt` |
| 5 | Hayashi Prop 2.A.1, CLT step (Lindeberg condition derived) | `fixreg_sqrt_n_gbar`, `fixreg_max_norm_le` |
| 5 | time regression (2.12.9)–(2.12.11) | `eq_2_12_9`, `eq_2_12_10`, `eq_2_12_11`, `trendWeight` |

## Hansen, Chapter 1 (p. 5)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 1.1, p. 5 | sample from the distribution `F` | `IsSampleFrom` |
| Definition 1.2, p. 5 | random sample (i.i.d.) | `RandomSample`; non-vacuity `randomSample_coord`, `randomSample_exists` |

## Hansen, Chapter 6: A Review of Large Sample Asymptotics (pp. 156–161)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 6.1, p. 156 | `Zₙ →p Z` iff `P[‖Zₙ − Z‖ ≤ δ] → 1` | `modes_tendstoInMeasure_iff_prob_le` (Mathlib `TendstoInMeasure`) |
| p. 156, remark | a random vector converges in probability iff each element does | `modes_tendstoInMeasure_euclidean_iff`, `modes_tendstoInMeasure_pi_iff` |
| Definition 6.2, p. 156 | convergence in distribution (cdfs at continuity points) | `cdf_tendstoInDistribution_iff` (real variables: equivalent to Mathlib's `TendstoInDistribution`); vectors: `cdf_tendsto_of_tendstoInDistribution_euclidean` (weak convergence ⇒ Definition 6.2), the converse is not formalised (corrections 6) |
| Theorem 6.1, p. 157 | WLLN, `Ȳ →p E Y` for i.i.d. `Y ∈ ℝᵏ`, `E‖Y‖ < ∞` | `theorem_6_1` (any separable Banach space); strong law `lln_slln` |
| Theorem 6.2, p. 157 | `n⁻¹ ∑ h(Yᵢ) →p E h(Y)` | `theorem_6_2` (also a.s.); matrices `lln_matrix` |
| Definition 6.3, p. 157 | consistency | `IsConsistent` |
| Theorem 6.3, p. 157 | multivariate Lindeberg–Lévy CLT | `theorem_6_3`, `theorem_6_3_hasLaw` |
| p. 157, remark | `V` may be singular | `theorem_6_3` assumes only `E‖Y‖² < ∞`; `clt_covMat_posSemidef`, `clt_covMat_quad` |
| Theorem 6.4, p. 158 | multivariate Lindeberg CLT for triangular arrays, (6.2), `νₙ² = λ_min(Vₙ)` | `theorem_6_4` (corrections 14); general forms `lindeberg_clt`, `lindeberg_clt_vector`, `lindeberg_clt_vector_quad` |
| Theorem 6.5, p. 158, (6.3) | heterogeneous CLT under `sup E‖Yₙᵢ‖^{2+δ} < ∞` | `theorem_6_5` (corrections 15), via `lyapunov_clt_vector`, `lindv_lindeberg_of_lyapunov`, `hclt_lyapunov_sum_le` |
| Theorem 6.6, p. 158 | CMT in probability, continuity at `c` | `theorem_6_6` (= Miao `gm_tendstoInMeasure_comp`), `theorem_6_6_pair` |
| Theorem 6.7, p. 158 | CMT in distribution, `P[Z ∈ D_g] = 0` | `theorem_6_7` (with `cmt_closure_preimage_subset`) |
| Theorem 6.8, p. 159, (6.4) | delta method | `theorem_6_8` (differentiability at `μ` only, corrections 5) |
| Theorem 6.8, p. 159, (6.5) | normal case `N(0, G'VG)` | `theorem_6_8_gaussian` (with `slutsky_map_multivariateGaussian_mulVecE`) |
| §6.6, p. 159 | plug-in estimator `θ̂ = g(μ̂)`, `μ̂ = n⁻¹ ∑ h(Yᵢ)` | `theorem_6_9`, `theorem_6_10` (as stated there) |
| Theorem 6.9, p. 159 | consistency in the smooth function model | `theorem_6_9` |
| Theorem 6.10, p. 159 | asymptotic normality in the smooth function model | `theorem_6_10` |
| §6.7, p. 160 | `o_p(1)`, `o_p(aₙ)`, `O_p(1)`, `O_p(aₙ)` | `Isop`, `stochorder_isop_one_iff`, `IsOpOne`, `stochorder_isOpOne_iff_limsup`, `IsOp` |
| §6.7, p. 160 | `o_p(1) ⇒ O_p(1)` | `stochorder_isOpOne_of_isop` |
| §6.7, p. 160 | `O_p(aₙ) ⇒ o_p(bₙ)` if `aₙ/bₙ → 0` | `stochorder_isop_of_isOp` |
| §6.7, p. 160 | `o_p(1) + o_p(1) = o_p(1)` | `stochorder_isop_add` |
| §6.7, p. 160 | `o_p(1) + O_p(1) = O_p(1)` | `stochorder_isOpOne_add_isop` |
| §6.7, p. 160 | `O_p(1) + O_p(1) = O_p(1)` | `stochorder_isOpOne_add` |
| §6.7, p. 160 | `o_p(1)o_p(1) = o_p(1)` | `stochorder_isop_mul` |
| §6.7, p. 160 | `o_p(1)O_p(1) = o_p(1)` | `stochorder_isop_mul_isOpOne`, `stochorder_isop_smul_isOpOne`, `stochorder_isop_of_norm_le_mul` |
| §6.7, p. 160 | `O_p(1)O_p(1) = O_p(1)` | `stochorder_isOpOne_mul`, `stochorder_isOpOne_smul` |
| Theorem 6.11, p. 160 | `E‖Zₙ‖^δ = O(aₙ) ⇒ Zₙ = O_p(aₙ^{1/δ})`; `o` version | `theorem_6_11`, `theorem_6_11_o` (with `stochorder_markov`, `stochorder_rpow_le`) |
| Theorem 6.12, p. 161 | `Zₙ →d Z`, `E‖Zₙ‖ ≤ C ⇒ E‖Z‖ ≤ C` | `theorem_6_12`, from `moments_lintegral_norm_le_liminf` |
| Definition 6.4, p. 161 | uniform integrability as `n → ∞` | `AsympUI` |
| Theorem 6.13, p. 161 | `E‖Zₙ‖^{1+δ} ≤ C ⇒` uniformly integrable | `theorem_6_13` (corrections 4) |
| Theorem 6.14, p. 161 | `Zₙ →d Z`, uniformly integrable ⇒ `E Zₙ → E Z` | `theorem_6_14` (vectors), `theorem_6_14_real`; integrability `AsympUI.integrable`, `AsympUI.eventually_lintegral_le` |
| Theorem 6.15, p. 161, (6.6) | `n^{-1/r} max |Yᵢ| →p 0` | `theorem_6_15` (corrections 16), `maxNorm` |
| p. 161, after (6.6) | `r` finite moments: the largest observation diverges slower than `n^{1/r}` | `theorem_6_15_randomSample`, `maxbound_isop`, `maxbound_asympUI_of_identDistrib` |
| Exercises | Chapter 6 has none | — |

## Hayashi, §2.1: Review of Limit Theorems (pp. 88–97)

| Source | Claim | Lean |
| --- | --- | --- |
| (2.1.1), p. 89 | convergence in probability (`P(|zₙ − α| > ε) → 0`) | `modes_tendstoInMeasure_iff_gt` |
| p. 89 | `zₙ →p α` iff `zₙ − α →p 0` | `modes_tendstoInMeasure_iff_sub` |
| (2.1.2), p. 89 | vectors and matrices element by element | `modes_tendstoInMeasure_euclidean_iff`, `modes_tendstoInMeasure_matrix_iff`, `PlimMat`, `cmt_plimMat_iff` |
| (2.1.3), p. 89 | almost sure convergence; vectors element by element | Mathlib `∀ᵐ ω, Tendsto`; `modes_ae_tendsto_euclidean_iff` |
| (2.1.4), p. 90 | mean-square convergence; vectors element by element | `TendstoMS` |
| (2.1.5a–c), p. 90 | convergence to a random variable via `zₙ − z → 0` | `modes_tendstoInMeasure_iff_sub` (Mathlib modes allow random limits throughout) |
| p. 90 | convergence in distribution (cdfs at continuity points); p ⇒ d | `cdf_tendstoInDistribution_iff` (real variables); `modes_tendstoInDistribution_of_tendstoInMeasure` |
| p. 91 | multivariate convergence in distribution theorem | `clt_multivariate_conv_dist` (Mathlib's Cramér–Wold) |
| Lemma 2.1, p. 91 | moments of the limit | false as printed: `lemma_2_1_printed_false`; corrected `lemma_2_1` (corrections 1) |
| Lemma 2.2(a), p. 91 | m.s. ⇒ p | `lemma_2_2_a`; `Lʳ` `modes_tendstoInMeasure_of_eLpNorm` |
| Lemma 2.2(b), p. 92 | a.s. ⇒ p | `lemma_2_2_b` |
| Lemma 2.2(c), p. 92 | d to a constant ⇔ p | `lemma_2_2_c` |
| Lemma 2.3(a), p. 92 | `plim a(zₙ) = a(plim zₙ)` | `lemma_2_3_a`, `theorem_6_6` |
| Lemma 2.3(b), p. 92 | `a(zₙ) →d a(z)` | `lemma_2_3_b` |
| p. 92 | `xₙ + yₙ`, `xₙyₙ`, `xₙ/yₙ`, `Yₙ⁻¹` preserve plims | `cmt_plim_add`, `cmt_plim_mul`, `cmt_plim_div`, `cmt_plimMat_inv`; matrices `cmt_plimMat_mul`, `cmt_plimMat_mulVec` |
| Lemma 2.4(a), p. 92 | `xₙ + yₙ →d x + α` | `lemma_2_4_a` |
| Lemma 2.4(b), p. 92 | `yₙ'xₙ →p 0` | `lemma_2_4_b`; matrix form `slutsky_isop_mulVecE` |
| Lemma 2.4(c), p. 92 | `Aₙxₙ →d Ax`; `N(0, AA')` | `lemma_2_4_c`, `lemma_2_4_c_gaussian` |
| Lemma 2.4(d), p. 93 | `xₙ'Aₙ⁻¹xₙ →d x'A⁻¹x` | `lemma_2_4_d` (general `slutsky_quadForm`) |
| (2.1.7), p. 93 | `yₙ →p 0 ⇒ xₙ + yₙ →d x` | `eq_2_1_7` |
| (2.1.8), p. 93 | `yₙ'xₙ ~a α'xₙ` | `eq_2_1_8` |
| Lemma 2.5, pp. 93–94 | delta method | `lemma_2_5`, `theorem_6_8`, `theorem_6_8_gaussian` |
| Lemma 2.5 proof, p. 94 | vector mean value theorem | false: `lemma_2_5_mvt_false` (corrections 2) |
| pp. 94–95 | consistency, asymptotic bias, CAN, `Avar` | `IsConsistent`, `IsAsymptoticallyNormal`, `delta_isAsymptoticallyNormal_of_tendstoInDistribution`; asymptotic bias is a definition only (not formalised) |
| p. 95 | Chebychev's weak LLN | `modes_chebychev_wlln` |
| p. 95 | Kolmogorov's second strong LLN | `lln_slln` (vectors and Banach spaces) |
| p. 96 | LLNs for vectors element by element | `lln_slln`, `theorem_6_1`, `modes_ae_tendsto_euclidean_iff` |
| p. 96 | Lindeberg–Lévy CLT (vector, via Cramér–Wold) | `theorem_6_3` |
| RQ 2.1.1, p. 96 | `lim zₙ = α ⇒ plim zₙ = α` | `modes_tendstoInMeasure_of_tendsto_const` |
| RQ 2.1.2, pp. 96–97 | m.s. ⇔ `E[(zₙ − z)'(zₙ − z)] → 0`; p ⇔ `P((zₙ − α)'(zₙ − α) > ε) → 0` | `modes_tendstoMS_iff_norm_sq`, `modes_tendstoInMeasure_iff_norm_sq_gt` (with `modes_integral_norm_sq_euclidean`) |
| RQ 2.1.3, p. 97 | Lemma 2.4(c) from (a) and (b) | the proof of `lemma_2_4_c` |
| RQ 2.1.4, p. 97 | `√n(θ̂ₙ − θ) →d N(0, σ²) ⇒ θ̂ₙ →p θ` | `stochorder_tendstoInMeasure_of_sqrt_tendstoInDistribution` (any limit) |
| RQ 2.1.5, p. 97 | `√n(1/z̄ₙ − 1/μ) →d N(0, σ²/μ⁴)` | tools `delta_method_real` (with Mathlib's scalar CLT); the question itself is for the Hayashi Ch 2 project |
| Analytical Exercise 1, p. 168 | `zₙ = n²` w.p. `1/n`: `plim zₙ = 0`, `E zₙ → ∞` | `moments_exercise_2_1` (with `moments_cex`, `moments_cex_integral`, `moments_cex_tendstoInMeasure`) |
| Analytical Exercise 2, p. 168 | Chebychev's weak LLN via `z̄ₙ →m.s. μ`, the hint's decomposition | `modes_chebychev_wlln`, `modes_mean_sq_eq_variance_add` |

## Hayashi, §2.12 Time Regressions (pp. 160–164) and Appendix 2.A (p. 165)

Only the Lindeberg–Feller parts are general infrastructure and are proved here; the OLS
statements built on them are Hayashi Ch 2 material.

| Source | Claim | Lean |
| --- | --- | --- |
| (2.12.1)–(2.12.4), pp. 160–161 | the time regression, OLS `b`, sampling error | Hayashi Ch 2 project (chapter-specific OLS algebra) |
| p. 161 | `Σ_{t≤n} t = n(n+1)/2`, `Σ_{t≤n} t² = n(n+1)(2n+1)/6` | `fixreg_sum_succ`, `fixreg_sum_succ_sq` |
| (2.12.5), p. 161 | `Σ xₜxₜ'` in closed form | Hayashi Ch 2 project (it is `Υₙ Qₙ Υₙ` with `eq_2_12_9`) |
| (2.12.6)–(2.12.8), pp. 161–162 | `Υₙ`, `Qₙ = Υₙ⁻¹(Σ xₜxₜ')Υₙ⁻¹`, `vₙ = Υₙ⁻¹ Σ xₜεₜ` | `trendWeight` (`Υₙ⁻¹xₜ = n^{−1/2}(1, t/n)'`), so `Qₙ = Σₜ trendWeight trendWeight'` and `vₙ = Σₜ εₜ trendWeight` |
| (2.12.9), p. 162 | `Qₙ` entries | `eq_2_12_9` |
| (2.12.10), p. 162 | `Qₙ → Q = [[1, 1/2], [1/2, 1/3]]` | `eq_2_12_10` |
| (2.12.11), p. 162 | `vₙ →d N(0, σ²Q)` | `eq_2_12_11` (finite variance suffices, corrections 18) |
| Prop 2.11, pp. 162–163 | `√n(α̂ − α)`, `n^{3/2}(δ̂ − δ)` jointly normal | Hayashi Ch 2 project (from `eq_2_12_10`, `eq_2_12_11` and Slutsky `lemma_2_4_c_gaussian`) |
| (2.12.12)–(2.12.15), RQs 2.12.1–2.12.2, pp. 163–164 | t-values, `s²` consistency | Hayashi Ch 2 project |
| Assumption 2.A.1, p. 165 | `X` nonrandom, `S_xx → Σ_xx` nonsingular | hypothesis `hS` of `fixreg_sqrt_n_gbar` (nonsingularity not needed for the CLT step) |
| Assumption 2.A.2, p. 165 | `εᵢ` i.i.d., `E εᵢ = 0`, `Var εᵢ = σ²` | `RandomSample` with `MemLp (ε 0) 2`, `E ε₀ = 0` |
| Prop 2.A.1, p. 165 | Prop 2.5's conclusions with fixed regressors, under a Lindeberg condition | CLT step `fixreg_sqrt_n_gbar` (Lindeberg condition derived, corrections 17); the remaining conclusions of Prop 2.5 are Hayashi Ch 2 material |
| p. 165 | `Var(gᵢ) = σ²xᵢxᵢ'` | the variance step of `fixreg_weighted_clt` (with `fixreg_quad_vecMulVec`) |
| p. 165 | the Lindeberg–Feller CLT | `lindeberg_clt`, `lindeberg_clt_vector` |

## Joint convergence of independent sequences (closer task, for Hansen Exercises 7.19, 8.18(b), 9.2)

| Source | Claim | Lean |
| --- | --- | --- |
| — | `Xₙ →d μ`, `Yₙ →d ν`, `Xₙ ⟂ Yₙ` for each `n` ⇒ `(Xₙ, Yₙ) →d μ ⊗ ν` (independent coupling of the limits), in `WithLp 2 (E × F)` and in `E × F` | `indjoint_tendstoInDistribution_toLp`, `indjoint_tendstoInDistribution` (law of an independent pair: `indjoint_map_toLp_eq`) |
| — | continuous mapping for the pair; `Xₙ ± Yₙ →d X ± Y`, `Xₙ + Yₙ →d μ ∗ ν` | `indjoint_continuous_comp`, `indjoint_add`, `indjoint_sub`, `indjoint_add_conv` |
| — | sum of independent normals: `N(0, S₁) ∗ N(0, S₂) = N(0, S₁ + S₂)`; `−Z ~ N(0, S)`; `Xₙ ± Yₙ →d N(0, S₁ + S₂)` | `indjoint_conv_multivariateGaussian`, `indjoint_map_neg_multivariateGaussian`, `indjoint_neg_gaussian`, `indjoint_add_gaussian`, `indjoint_sub_gaussian` |
| — | stacking: `(Xₙ', Yₙ')' →d N(0, diag(S₁, S₂))`; `diag(S₁, S₂) ⪰ 0` | `indjoint_stack_gaussian`, `indjoint_map_stack_multivariateGaussian`, `indjoint_fromBlocks_posSemidef` |

## Not formalised and deferred

| Source | Claim | Status |
| --- | --- | --- |
| Hansen Definition 6.2, Hayashi p. 90, random vectors | cdf convergence at continuity points ⇒ weak convergence in `ℝᵏ` | not formalised (the direction weak ⇒ cdf is `cdf_tendsto_of_tendstoInDistribution_euclidean`): it needs multivariate tightness from orthant probabilities and uniqueness of a law on `ℝᵏ` from its cdf at a dense set of continuity points (Mathlib has neither); the library works with weak convergence for vectors (corrections 6) |
| — | none of the proposal's decision-6 DEFERRED items arise in Hansen Ch 6, Hayashi §2.1, §2.12 or Appendix 2.A | — |

## Supporting declarations

`randomSample_measurable_sampleMean`, `lln_aestronglyMeasurable_sampleMean`,
`lln_sampleMeanMat_apply`, `lln_memLp_two_coord`, `clt_integral_euclidean_apply`,
`clt_sqrt_mul_inv`, `clt_tendstoInDistribution_congr_law`, `modes_tendstoInMeasure_comp_lipschitz`,
`cmt_plim_prod`, `cmt_closure_preimage_subset`, `IsOpOne.exists_pos`, `mulVecE`,
`slutsky_mulVecE_apply`, `slutsky_continuous_mulVecE`, `slutsky_mulVecE_sub`,
`slutsky_norm_le_sum_abs_euclidean`, `slutsky_norm_mulVecE_le`, `slutsky_isop_finset_sum`,
`slutsky_inner_mulVecE`, `slutsky_tendstoInDistribution_id_of_hasLaw`, `delta_remainder_le`,
`moments_exists_trunc`, `moments_indicator_le`, `moments_clamp_err`, `moments_exists_clamp`,
`moments_cut`, `moments_cex_tendstoInDistribution`; pass 2:
`lindeberg_remainder_le_split`, `lindeberg_abs_one_sub_sub_exp_le`, `lindeberg_variance_le`,
`lindv_inner_eq_sum`, `lindv_integral_inner_sq`, `lindv_indicator_inner_le`,
`lindv_integrable_indicator`, `lindv_posSemidef_of_tendsto`, `lindv_sum_integral_inner_sq`,
`lindv_indicator_le_rpow`, `hclt_norm_sq_eq_dotProduct`, `hclt_lambdaMin_pos`,
`hclt_lambdaMin_le`, `hclt_invSqrt_props`, `hclt_mulVecE_sum`, `hclt_integral_mulVecE_eq_zero`,
`maxbound_norm_le_maxNorm`, `maxbound_exists_le_of_le`, `maxbound_measure_lt_le`,
`maxbound_tendsto_measure_lt`, `cdf_measure_singleton_eq_zero`, `cdf_dense_continuousAt`,
`cdf_map_eq`, `fixreg_sum_diag_vecMulVec`, `fixreg_tail_tendsto`,
`fixreg_indicator_smul_le`.
