# Source map: F3 Sampling Distributions

Shared infrastructure for Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022;
manuscript pages) and Fumio Hayashi, *Econometrics* (Princeton University Press, 2000). F3 is not a
book chapter: it proves the general distribution theory that the chapter projects import, and the
chapters state their own numbered results as corollaries. The rows below list every place in the
books where an F3 fact is stated or used, with the theorem that proves it. Hayashi's formulas
were read from the page images (pp. 33–42 and 511–517). Lean names are relative to
`Econometrics.SamplingDistributions`; modules are in `EMFSamplingDistributions/`. Departures and
printed errors are in [corrections](corrections.md).

Dependencies: Mathlib v4.34.0 (`gammaMeasure`, `gaussianReal`, `stdGaussian`,
`multivariateGaussian`, `HasLaw`, `HasGaussianLaw`, `cdf`, `StieltjesFunction`, `complexMGF`,
`condDistrib`, `condExp`, `cond`, `Measure.pi`, integration by parts on the line) and
F1 `EMFMatrixAlgebra` (`eigenH`, `eigen_H_orthonormal`, `eigen_quadForm`, `idem_eigenvalues`,
`idem_rank_eq_trace`, `idem_eigenvalues`, `theorem_A_3`). The declared dependency
`EMFInequalities` (F2) is not used.

## The proposal's pass-1 list (proposal §2.1, row F3)

| Item | Claim | Lean |
| --- | --- | --- |
| 1 | `χ²ₖ := Γ(k/2, 1/2)` | `chiSq`, `chisq_isProbabilityMeasure`, `chisq_sFinite` |
| 1 | `‖Z‖² ~ χ²ₖ` for `Z ~ N(0, Iₖ)` | `gq_normSq`; for independent coordinates `chisq_hasLaw_sum_sq`, `gq_sum_sq`; `Z² ~ χ²₁` `chisq_sq_gaussian` |
| 1 | additivity of independent chi-squares | `chisq_add` (from `chisq_gamma_add`) |
| 1 | mean `k`, variance `2k` | `chisq_mean_variance` (from `chisq_gamma_moments`, `chisq_gamma_mean_variance`) |
| 1 | `X'Σ⁻¹X ~ χ²ₖ` for `X ~ N(0, Σ)`, `Σ > 0` | `gq_mahalanobis` (with a mean `μ`) |
| 1 | support, no atoms | `chisq_ae_nonneg`, `chisq_ae_pos`, `chisq_singleton`, `chisq_absolutelyContinuous` |
| 1 | laws from moment generating functions on an interval | `chisq_ext_of_mgf`, `chisq_hasLaw_of_mgf`; gamma integrals `chisq_integral_gammaMeasure`, `chisq_integrable_gammaMeasure_iff`, `chisq_gamma_rpow_exp`, `chisq_mgf_gammaMeasure`, `chisq_mgf`; `chisq_mgf_sq_gaussian` |
| 2 | `Z'AZ ~ χ²_{rank A}`, `A` symmetric idempotent (rank = trace from F1) | `gq_quadForm_idempotent`, `gq_quadForm_eq_dotProduct` |
| 2 | Cochran: `Z'AZ ⟂ Z'BZ` for symmetric idempotent `A`, `B`, `AB = 0` | `gq_cochran_indep` |
| 2 | `LZ ⟂ Z'AZ` when `LA = 0` | `gq_linear_quad_indep`; vector form `gq_indepFun_mulVec`; operator form `gq_indepFun_of_adjoint` |
| 2 | `σ`-scaled versions for `N(0, σ²I)` | `gq_standardise`, `gq_quadForm_scaled`, `gq_linear_quad_indep_scaled`, `gq_orthogonal_scaled` |
| 2 | Gaussian coordinates, orthogonal invariance, affine maps | `gq_coord`, `gq_orthogonal_invariance`, `gq_hasLaw_orthogonal`, `gq_affine`, `gq_whitening`, `gq_sqrt_facts` |
| 3 | `t_m` = law of `Z/√(V/m)`; `F(m₁, m₂)` = law of `(V₁/m₁)/(V₂/m₂)` | `studentT`, `fDist`, `tf_hasLaw_studentT`, `tf_hasLaw_fDist`, `tf_hasLaw_prod`, `tf_studentT_isProbabilityMeasure`, `tf_fDist_isProbabilityMeasure` |
| 3 | densities of `t` and `F` | not formalised: the laws are used through the properties below (see corrections, departure 3) |
| 3 | symmetry of `t` | `tf_studentT_map_neg` |
| 3 | `t² ~ F(1, m)` | `tf_studentT_sq` |
| 3 | `1/F ~ F(m₂, m₁)` | `tf_fDist_map_inv` |
| 3 | continuity of the distribution functions | `tf_studentT_singleton`, `tf_fDist_singleton`, `cv_chiSq_continuous`, `cv_studentT_continuous`, `cv_fDist_continuous` |
| 3 | noncentral `χ²ₖ(λ)` = law of `‖Z + μ‖²`, depends on `μ` only through `‖μ‖² = λ` | `ncShift`, `ncChiSq`, `nc_isProbabilityMeasure`, `nc_norm_ncShift`, `nc_map_shift_eq`, `nc_hasLaw`, `nc_zero` |
| 3 | mean `k + λ` | `nc_integral_normSq`, `nc_mean` |
| 3 | stochastic monotonicity in `λ` | `nc_mono` (from `nc_gauss_window_anti`, `nc_section_anti`), `nc_power_mono` |
| 3 | noncentral `F` | `ncFDist`, `nc_hasLaw_ncFDist`, `nc_ncFDist_zero` |
| Hansen (28.37), p. 918 | `χ²ₖ(λ)` = Poisson mixture `Σᵢ e^{−λ/2}(λ/2)ⁱ/i! χ²_{k+2i}` | `ncmW`, `ncmMix`, `ncm_eq_mix` (by mgfs: `ncm_mgf`, `ncmMgf`, `ncm_mix_lintegral_exp`; tools `ncm_tilt_pdf`, `ncm_tilt`, `ncm_tilt_integral`, `ncm_tilt_moments`, `ncm_pi_mgf`, `ncm_pi_coord`, `ncm_map_sumSq`, `ncm_eq_map`, `ncm_rpow_half`, `ncm_hasSum_w_pow`, `ncm_hasSum_w`, `ncm_w_nonneg`, `ncm_w_succ`, `ncm_mix_isProbabilityMeasure`) |
| Hansen (28.37), p. 918 | density `f_k(x, λ) = Σᵢ wᵢ f_{k+2i}(x)` | `ncmDens`, `ncm_dens_summable`, `ncm_density` (bound `ncm_gammaPDF_le`) |
| Hansen, p. 891 (`F_r(x, λ)`) | distribution function `F_k(x, λ) = Σᵢ wᵢ F_{k+2i}(x)` | `ncm_cdf`, `ncm_hasSum_apply` |
| Hansen, Thm 28.16, p. 918 | `x f_k(x, λ) = k f_{k+2}(x, λ) + λ f_{k+4}(x, λ)` (as laws) | `ncm_withDensity_id` (from `ncm_gammaPDF_mul_id`, `ncm_chisq_withDensity_id`); the density form is the Hansen Ch 28 project's `theorem_28_16` |
| — | `χ²ₖ(λ)` charges `(0, c)` | `ncm_chisq_Ioo_pos`, `ncm_Ioo_pos` |
| 4 | `q_τ(F) = inf {x : F x ≥ τ}` | `quantile`, `quantile_set_nonempty`, `quantile_set_bddBelow` |
| 4 | Galois connection with the cdf | `quantile_le_iff`, `lt_quantile_iff` |
| 4 | monotone in `τ`, left continuous | `quantile_mono`, `quantile_leftContinuous` |
| 4 | `P(X ≤ q_τ) ≥ τ`; continuous cdf ⇒ `F(q_τ) = τ` | `quantile_le_cdf`, `cdf_quantile_eq`; uniqueness `quantile_eq_of_cdf_eq` |
| 4 | probability integral transform and its inverse | `quantile_pit`, `quantile_inverse_pit`; no atoms ⇒ continuity `quantile_cdf_continuous`, `quantile_measureReal_Iio` |
| 4 | quantiles of `χ²`, `t`, `F` exist and are unique | `cv_chiSq_quantile`, `cv_studentT_quantile`, `cv_fDist_quantile`, via `cv_cdf_lt`, `cv_chiSq_pos`, `cv_chiSq_Ioi`, `cv_studentT_pos`, `cv_fDist_pos`, `cv_chiSq_cdf_lt`, `cv_studentT_cdf_lt`, `cv_fDist_cdf_lt`, `cv_cdf_nonpos`, `cv_fDist_ae_pos` |
| 4 | critical values with `P(X > c) = α` | `quantile_upper_tail`, `quantile_two_sided`, `cv_chiSq_critical`, `cv_fDist_critical`, `cv_studentT_critical` |

## Hansen, Chapter 5, Normal Regression (pp. 138–155)

| Source | Claim | Lean |
| --- | --- | --- |
| §5.2, p. 138 | standard normal density `φ`, distribution `Φ` | Mathlib `gaussianReal`, `gaussianPDFReal`; not restated |
| Thm 5.1, p. 139 | moments of `N(0, 1)`: finite, odd ones zero, `(2m − 1)!!`, `E|Z|^r` | not in F3 pass 1 (not in the proposal's F3 list); finiteness is Mathlib `memLp_id_gaussianReal`; left to the Hansen Ch 5 project |
| §5.2, p. 139 | `X = μ + σZ ~ N(μ, σ²)`, density by change of variables | Mathlib `gaussianReal_map_const_mul`, `gaussianReal_map_add_const`; density not restated |
| §5.2, p. 140 | tables of cdf and quantile commands (MATLAB, R, Stata) | software: not formalised; the functions they compute are `cdf` and `quantile` (`cv_*_quantile`) |
| §5.3, p. 140 | `Z ~ N(0, Iₖ)` has independent `N(0, 1)` coordinates | `gq_coord` (Mathlib `stdGaussian` is defined as the pushforward of the product law) |
| §5.3, p. 141 | `X = μ + BZ ~ N(μ, BB')`; density for `Σ > 0` | Mathlib `multivariateGaussian` (with `B = Σ^{1/2}`); the density formula is not derived (corrections, departure 3) |
| Thm 5.2, p. 141 | `Y = a + BX ~ N(a + Bμ, BΣB')` | `gq_affine` |
| Thm 5.3.1, p. 141 | `E X = μ`, `var X = Σ` | Mathlib `integral_id_multivariateGaussian`, `covariance_eval_multivariateGaussian` |
| Thm 5.3.2, p. 141 | jointly normal: uncorrelated ⇔ independent | ⇐ is Mathlib (independent ⇒ zero covariance); ⇒ `gq_indepFun_of_adjoint`, `gq_indepFun_mulVec` (Mathlib `HasGaussianLaw.indepFun_of_covariance_inner`) |
| Thm 5.3.3, p. 141 | = Theorem 5.2 | `gq_affine` |
| Thm 5.3.4, p. 141 | `X ~ N(0, Iₖ)` ⇒ `X'X ~ χ²ₖ` | `gq_normSq` |
| Thm 5.3.5, p. 141 | `X ~ N(0, Σ)`, `Σ > 0` ⇒ `X'Σ⁻¹X ~ χ²ₖ` | `gq_mahalanobis` (`μ = 0`) |
| Thm 5.3.6, p. 141 | `X ~ N(μ, Σ)`, `Σ > 0` ⇒ `X'Σ⁻¹X ~ χ²_r(μ'Σ⁻¹μ)` | `nc_quadForm_multivariateGaussian` |
| Thm 5.3.7, p. 141 | `Z/√(Q/k) ~ t_k` | `tf_hasLaw_studentT` (the definition of `studentT`) |
| Thm 5.3.8, p. 141 | conditional normal distributions `Y \| X`, `X \| Y` | `gc_condDistrib` (via `condDistrib`); usable form `gc_indep`, `gc_resid_law`, `gc_resid_mean`, `gc_resid_cov`; bivariate `gc_biv_condDistrib`, `gc_biv_rho`; `X \| Y` is the same theorem with the roles exchanged |
| §5.4, p. 142 | jointly normal `(Y, X)`: `e ⟂ X`, homoskedastic linear CEF | `gc_indep`, `gc_condExp`, `gc_biv_condExp`; the regression statement is the Hansen Ch 5 project's |
| Thm 5.6, p. 146 | `ê ⟂ β̂` given `X` | ingredient `gq_indepFun_mulVec` (`L = (X'X)⁻¹X'`, `A = M`, `LM' = 0`); the theorem is the Ch 5 project's |
| Thm 5.7, p. 146 | `(n − k)s²/σ² ~ χ²_{n−k}` | ingredient `gq_quadForm_scaled` with `A = M`, rank `n − k` from F1 `idem_rank_annMat` |
| Thm 5.8, p. 147 | `T ~ t_{n−k}` | ingredients `tf_hasLaw_studentT`, `gq_linear_quad_indep_scaled` |
| Thm 5.9, p. 148 | exact coverage of the t interval | ingredient `cv_studentT_critical` |
| Thm 5.10, p. 149 | `n − k ≥ 61` ⇒ `±2` SE coverage ≥ 0.95 | Hansen Ch 5 project (a certified numerical bound on a `t` quantile) |
| Thm 5.11, p. 149 | interval for `σ²` | ingredient `cv_chiSq_quantile` |
| Thms 5.12–5.13, pp. 151–152 | t test; `F ~ F_{q, n−k}` under `H₀` | ingredients `cv_studentT_critical`, `gq_cochran_indep`, `tf_hasLaw_fDist`, `cv_fDist_critical` |
| Ex 5.1, p. 153 | `Q ~ χ²_r`: `E Q = r`, `var Q = 2r` | `chisq_mean_variance` |
| Ex 5.2, p. 153 | `e ~ N(0, Iₙσ²)`, `H'H = Iₙ` ⇒ `H'e ~ N(0, Iₙσ²)` | `gq_orthogonal_scaled` (`σ = 1`: `gq_orthogonal_invariance`) |
| Ex 5.3, p. 153 | `e ~ N(0, Σ)`, `Σ = AA'` ⇒ `A⁻¹e ~ N(0, Iₙ)` | `gq_whitening` |
| Ex 5.8, p. 154 | symmetric density ⇒ `F(−u) = 1 − F(u)` | `quantile_cdf_neg` (for every symmetric law without atoms; corrections, departure 5) |
| Exs 5.4–5.7, 5.9–5.12 | regression exercises | Hansen Ch 5 project |

## Hansen, Chapter 9, Hypothesis Testing (pp. 221–256)

| Source | Claim | Lean |
| --- | --- | --- |
| §9.4–9.6 | critical values `P(|Z| > c) = α`, `P(χ²_q > c) = α`; p-values | `quantile_upper_tail`, `quantile_two_sided`, `cv_chiSq_critical`; p-values uniform under `H₀` (continuous null law) `quantile_pit` |
| §9.22, (9.20), p. 249 | `Z_h'V⁻¹Z_h ~ χ²_q(λ)`, `λ = h'V⁻¹h` | `nc_quadForm_multivariateGaussian`, `ncChiSq`, `nc_hasLaw` |
| Thm 9.11, p. 250 | `P(χ²_q > c) = α` and the local power `P(χ²_q(λ) > c)` | `cv_chiSq_critical`, `ncChiSq`; the convergence statement is the Ch 9 project's |
| p. 250 | "the asymptotic power functions are monotonically increasing in `λ`" | `nc_power_mono` (from `nc_mono`) |
| p. 250 | `λ = 3.85, 4.96, 5.77` at 50% power | numerical: not formalised |

## Hansen, Chapter 24, Quantile Regression (pp. 789–810)

| Source | Claim | Lean |
| --- | --- | --- |
| §24.4, p. 792 | `q_τ` "the value such that `P(Y ≤ q_τ) = τ`", `τ ∈ [0, 1]` | corrected definition `quantile`; `cdf_quantile_eq`, `quantile_eq_of_cdf_eq`; counterexample `quantile_printed_def_false` (corrections, item 2) |
| §24.4, p. 793 | `q_τ` increasing in `τ` | `quantile_mono` (unconditional; the conditional version is the Ch 24 project's) |
| §24.12, p. 804 | `U = F(Y | X) ~ U[0, 1]`, `Y = q_U` | `quantile_pit`, `quantile_inverse_pit` (unconditional; conditional versions are the Ch 24 project's) |
| Thms 24.1–24.2 etc. | check-function minimisation, regression | Hansen Ch 24 project |

## Hayashi, §1.4, Hypothesis Testing under Normality (pp. 33–42)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 34, bullets | jointly normal: uncorrelated ⇔ independent; linear functions of normals are normal | `gq_indepFun_of_adjoint`, `gq_indepFun_mulVec`; `gq_affine` |
| (1.4.1), p. 34 | `ε | X ~ N(0, σ²Iₙ)` | hypothesis form `HasLaw ε (multivariateGaussian 0 (σ² • 1))`; `ε/σ ~ N(0, Iₙ)` is `gq_standardise` |
| (1.4.2), p. 35 | `(b − β) | X ~ N(0, σ²(X'X)⁻¹)` | `gq_affine` (with `B = (X'X)⁻¹X'`); the proposition is the Hayashi Ch 1 project's |
| (1.4.3), p. 35 | `z_k ~ N(0, 1)` | `gq_affine` and Mathlib `gaussianReal` |
| Prop 1.3, p. 36 | `t_k ~ t(n − K)` | ingredients `gq_quadForm_scaled` (part (1)), `gq_linear_quad_indep_scaled` (part (2)), `tf_hasLaw_studentT` |
| fn. 15, p. 36 | `x/√(y/m) ~ t(m)` for independent `x ~ N(0, 1)`, `y ~ χ²(m)` | `tf_hasLaw_studentT` (definitional) |
| fn. 16, p. 37 | `x ~ N(0, Iₙ)`, `A` idempotent ⇒ `x'Ax ~ χ²(rank A)` | corrected (symmetric `A`): `gq_quadForm_idempotent`; counterexample `gq_fn16_printed_false` (corrections, item 1) |
| fn. 17, p. 37 | idempotent ⇒ `rank = trace` | F1 `EMFMatrixAlgebra.idem_rank_eq_trace` (symmetric idempotent) |
| fn. 18, p. 37 | `x ⟂ y` ⇒ `f(x) ⟂ g(y)` | Mathlib `IndepFun.comp` (measurable `f`, `g`; corrections, departure 6) |
| p. 37, Steps 1–3 | `Prob(−t_{α/2} < t < t_{α/2}) = 1 − α`; size `α` | `cv_studentT_critical`, `quantile_two_sided` |
| (1.4.6), p. 38 | the level `1 − α` confidence interval | Hayashi Ch 1 project (from `cv_studentT_critical`) |
| (1.4.7), p. 39 | `Prob(−|t_k| < t < |t_k|) = 1 − p` | `quantile_cdf_neg` (symmetry), `cv_studentT_continuous` |
| Prop 1.4, p. 41 | `F ~ F(#r, n − K)` | ingredients `gq_mahalanobis` (part (1)), `gq_quadForm_scaled` (part (2)), `gq_linear_quad_indep_scaled` (part (3)), `tf_hasLaw_fDist` |
| fn. 19, p. 41 | `x ~ N(μ, Σ)`, `Σ` nonsingular ⇒ `(x − μ)'Σ⁻¹(x − μ) ~ χ²(m)` | `gq_mahalanobis` |
| p. 42, Step 2 | `F_α(#r, n − K)` leaves `α` in the upper tail | `cv_fDist_critical`, `cv_fDist_quantile` |
| RQ 1.4.5, p. 46 | `F_α(1, m) = t_{α/2}(m)²` | `tf_studentT_sq` (the law identity `t² ~ F(1, m)`); the quantile identity is the Hayashi Ch 1 project's |
| t-table, F-table values (2.042, 2.92) | numerical | not formalised |

## The proposal's pass-2 list (proposal §2.1, row F3)

| Item | Claim | Lean |
| --- | --- | --- |
| 1 | `(X, Y)` jointly Gaussian, `Σ_XX` nonsingular: `Y − BX ⟂ X`, `B = Σ_YX Σ_XX⁻¹` | `gcCov`, `gcCoef`, `gcResid`, `gc_resid_apply`, `gc_memLp`, `gc_cov_resid`, `gc_hasGaussianLaw_resid`, `gc_indep` |
| 1 | `Y − BX ~ N(μ_Y − Bμ_X, Σ_YY − Σ_YX Σ_XX⁻¹ Σ_XY)` | `gc_resid_mean`, `gc_resid_cov`, `gc_cov_posSemidef`, `gc_resid_law` |
| 1 | `condDistrib Y X = N(μ_Y + B(x − μ_X), Σ_YY − Σ_YX Σ_XX⁻¹ Σ_XY)` a.e. | `gc_condDistrib` (from `gc_condDistrib_add`, `gc_map_add_const`) |
| 1 | `E[Y \| X] = μ_Y + B(X − μ_X)` | `gc_condExp` (from `gc_condExp_add`) |
| 1 | bivariate case with correlation `ρ` | `gc_biv_indep`, `gc_biv_resid_law`, `gc_biv_condDistrib`, `gc_biv_rho`, `gc_biv_condExp`; non-vacuity `gc_biv_instance` |
| 2 | `φ`, `Φ`: closed form, symmetry, `φ' = −xφ`, `Φ' = φ`, `0 < Φ < 1`, limits | `normPDF`, `normCDF`, `ncdf_pdf_eq`, `ncdf_pdf_pos`, `ncdf_pdf_neg`, `ncdf_pdf_le`, `ncdf_pdf_lt_half`, `ncdf_hasDerivAt_pdf`, `ncdf_continuous_pdf`, `ncdf_eq_integral`, `ncdf_one_sub_eq_integral`, `ncdf_sub_eq_intervalIntegral`, `ncdf_neg`, `ncdf_hasDerivAt`, `ncdf_continuous`, `ncdf_strictMono`, `ncdf_pos`, `ncdf_lt_one`, `ncdf_zero`, `ncdf_tendsto_atBot`, `ncdf_tendsto_atTop`, `ncdf_singleton`, `mills_pdf_tendsto_atTop`, `mills_pdf_tendsto_atBot` |
| 2 | integrals against `N(0, 1)`; partial moments `∫_c^∞ xφ`, `∫_c^∞ x²φ` and lower tails | `ncdf_integrable_pow_mul_pdf`, `ncdf_integrable_pdf`, `ncdf_setIntegral_eq`, `ncdf_measureReal_eq`, `ncdf_integral_Ioi_mul`, `ncdf_integral_Ioi_sq`, `ncdf_integral_Iic_mul`, `ncdf_integral_Iic_sq`, `ncdf_tendsto_mul_pdf_atTop` |
| 2 | Mills ratios `λ = φ/Φ` (Hansen), `φ/(1 − Φ)` (Hayashi) | `millsLower`, `millsUpper`, `ncdf_millsUpper_eq`, `ncdf_millsLower_pos`, `ncdf_millsUpper_pos` |
| 2 | `(log Φ)' = λ`, `−(log Φ)'' = λ(t + λ) ∈ (0, 1)` | `mills_hasDerivAt_logCdf`, `mills_deriv_logCdf`, `mills_hasDerivAt_lower`, `mills_hasDerivAt_deriv_logCdf`, `mills_lower_factor` (from `tn_millsLower_factor`), `tn_millsLower_add_pos` |
| 2 | `λ` decreasing and convex | `mills_lower_strictAnti`, `mills_lower_convexOn`; Hayashi's ratio `mills_upper_strictMono`, `mills_upper_convexOn` (via `mills_sampford`, `mills_upper_ge_sampford`, `mills_hasDerivAt_upper_deriv`) |
| 2 | `λ(t) ≤ 1 + \|t\|`; `λ(v) > v`, `λ(v) ≤ (v + √(v² + 4))/2` | `mills_lower_le`; `tn_millsUpper_gt`, `mills_upper_le` |
| 2 | `−log Φ(t) ≤ log √(2π) + t²/2 + log(1 + \|t\|)` | `mills_neg_log_cdf_le` |
| 2 | log-concavity of `Φ` | `mills_logCdf_strictConcaveOn` |
| 3 | `E[Z \| Z > c]`, `var[Z \| Z > c]`, both tails, positivity | `tn_mean_Ioi`, `tn_var_Ioi`, `tn_mean_Iic`, `tn_var_Iic`, `tn_var_factor`, `tn_millsLower_factor`, `tn_second_moment_Ioi`, `tn_hayashi_8_2_3`; tools `tn_map_std`, `tn_measurableEmbedding`, `tn_setIntegral_Ioi`, `tn_setIntegral_Iic`, `tn_integral_cond`, `tn_prob_Ioi`, `tn_prob_Iic`, `tn_partial_mean_Ioi`, `tn_partial_sq_Ioi`, `tn_partial_mean_Iic`, `tn_partial_sq_Iic`, `tn_memLp_cond`, `tn_measure_Ioi_ne_zero`, `tn_measure_Iic_ne_zero`, `tn_hasLaw_cond`, `tn_cond_eq_withDensity` |
| 4 | Stein's lemma, scalar | `stein_scalar` (`stein_hasDerivAt_pdf`, `stein_integrable_iff`); instance `stein_scalar_id` |
| 4 | Stein's lemma, multivariate (sections differentiable a.e., for `x/‖x‖²`) | `stein_coord`, `stein_div`; instance `stein_coord_id` |
| 5 | `W_m(n, Σ)` = law of `∑ᵢ YᵢYᵢ'`, `Yᵢ` iid `N(0, Σ)` | `wishartStat`, `wishart`, `wish_measurable_stat`, `wish_rows`, `wish_kron_mulVec`, `wish_stat_rows`, `wish_reindex`, `wish_smul`, `wish_one` |
| 5 | Theorem 11.10 | `wish_sampleCov`, `wish_hasLaw_sampleCov` (centring matrix: `wishCentre`, `wish_centre_apply`, `wish_centre_herm`, `wish_centre_symm`, `wish_centre_rowSum`, `wish_centre_idem`, `wish_centre_trace`, `wish_centre_sum`, `wish_centre_rows`, `wish_sampleCov_eq`) |
| 5 | `Ȳ ⟂ Σ̂` | `wish_mean_indep`, `wish_mean_indep_rows` |
| 5 | Theorem 11.11 | not formalised (see below) |
| 5 | Theorem 11.12 with the correct scaling; printed scaling refuted | `m = 1`: `wish_hotelling_one` (`wishHotelling`, `wish_hotelling_fin_one`, `wish_mean_law_one`, `wish_sampleVar_one`, `wish_sampleCov_nonneg`); `wish_hotelling_printed_false`, `wish_hotelling_constants`; general `m` not formalised |
| 6 | densities of `t` and `F` | not formalised (optional; corrections, departure 3) |

## Hansen, Chapter 11, §11.17 Multivariate Normal* (pp. 328–330)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 329 | `Y` with independent `N(μ, Σ)` rows: `vec(Y') ~ N(·, Iₙ ⊗ Σ)` | the representation of `wishart`, `wish_sampleCov`: `multivariateGaussian (wishRowMean μ) (1 ⊗ₖ Σ)` on `EuclideanSpace ℝ (r × c)` |
| Def 11.2, p. 329 | `W = Y'Y ~ W_m(n, Σ)` for `Y ~ N(μ, Iₙ ⊗ Σ)` | `wishart` (with `μ = 0`); the printed general `μ` refuted: `wish_def_printed_false` (corrections, item 3) |
| p. 329 | `W ~ W₁(n, σ²)` ⇒ `W ~ σ²χ²ₙ` | `wish_one` |
| p. 329 | `Σ̂ = (n − 1)⁻¹ ∑(Yᵢ − Ȳ)(Yᵢ − Ȳ)'` | `wishSampleCov`, `wishMean` |
| Thm 11.10, p. 329 | `Σ̂ ~ W_m(n − 1, Σ/(n − 1))` | `wish_sampleCov`, `wish_hasLaw_sampleCov` |
| Thm 11.11, p. 329 | `(α'W⁻¹α)⁻¹ ~ χ²_{n−m+1}/(α'Σ⁻¹α)` | not formalised: needs `W` invertible a.s. (`n ≥ m`) and the conditional argument given `Y₂`; left to the Hansen Ch 11 project or a later F3 pass (checked by hand: correct as printed for `n ≥ m`; proof slip `M₂ = I_{m−1} − …` should be `Iₙ − …`, corrections, item 5) |
| p. 329 | `T² = n(Ȳ − μ)'Σ̂⁻¹(Ȳ − μ)` | `wishHotelling` |
| proof of Thm 11.12, p. 330 | `Ȳ` independent of `Σ̂` | `wish_mean_indep` |
| Thm 11.12, p. 330 | `T² ~ m/((n − m)(n − 1)) F(m, n − m)` | false as printed: `wish_hotelling_printed_false` (`m = 1`, `n ≥ 3`), `wish_hotelling_constants`; correct `m(n − 1)/(n − m) F(m, n − m)` proved for `m = 1`: `wish_hotelling_one`; general `m` not formalised (needs Theorem 11.11) (corrections, item 4) |

## Hansen, Chapters 25, 27, 28 (Mills ratios, truncation, Stein)

| Source | Claim | Lean |
| --- | --- | --- |
| §25.5, pp. 816–817 | `h_probit = λ = φ/Φ`, `H_probit = λ(x + λ) > 0`; `Φ` log-concave | `mills_hasDerivAt_logCdf`, `mills_lower_factor`, `mills_logCdf_strictConcaveOn` (the general "log-concave density ⇒ log-concave cdf" is not formalised; corrections, departure 11) |
| Ex 25.6 (a), (b), p. 827 | `(log Φ)' = λ`, `−(log Φ)'' = λ(x + λ)` | `mills_hasDerivAt_logCdf`, `mills_hasDerivAt_deriv_logCdf` |
| (25.17), p. 826 | `(log Φ)' = λ ≤ 1 + \|t\|` | `mills_hasDerivAt_logCdf`, `mills_lower_le` |
| proof of Thm 25.2, p. 826 | `\|log Φ(t)\| = −log Φ(t) ≤ log √(2π) + t²/2 + log(1 + \|t\|) ≤ log √(2π) + t²/2 + \|t\|` | `mills_neg_log_cdf_le` |
| §25.12 (IV probit), §27.10 Heckman (27.7), Ex 27.8 | bivariate normal conditioning `S* \| Y ~ N(…, 1 − σ₂₁²/σ²)` | `gc_biv_condDistrib`, `gc_biv_rho` (the likelihoods are the chapter projects') |
| (27.2), p. 856 | censored mean `m(X) = X'βΦ(X'β/σ) + σφ(X'β/σ)` | `tn_censored_mean` |
| (27.3), p. 856 | truncated mean `m#(X) = X'β + σλ(X'β/σ)` | `tn_truncated_mean` |
| §27.3, p. 856 | `m* ≤ m ≤ m#`, strict when censoring has positive probability | `tn_mean_order` (strict) |
| §27.5, p. 858 | `λ' < 0` | `mills_lower_strictAnti`, `mills_hasDerivAt_lower` |
| Ex 27.1, p. 867 | derive (27.2), (27.3) | `tn_censored_mean`, `tn_truncated_mean` |
| Ex 27.2, p. 867 | truncation from above: `E[Y \| Y* ≤ τ] = μ − σλ((τ − μ)/σ)` | `tn_mean_Iic` (the regression consequences are the Ch 27 project's) |
| Thm 28.12, p. 896 | James–Stein (proof deferred to *P&S* Thm 15.3, via Stein's lemma) | the Stein identity: `stein_scalar`, `stein_coord`, `stein_div`; the James–Stein risk computation (with `E‖Z‖⁻² < ∞` for `K ≥ 3`) is the Hansen Ch 28 project's |

## Hayashi, Review Question 1.1.4 (p. 14)

| Source | Claim | Lean |
| --- | --- | --- |
| RQ 1.1.4, hint, p. 14 | `(y, x)` jointly normal ⇒ `E(y \| x) = β₁ + β₂x` and `Var(y \| x)` free of `x` | `gc_biv_condExp`, `gc_biv_condDistrib` (conditional law `N(·, σ_y² − σ_xy²/σ_x²)`); the review question itself is the Hayashi Ch 1 project's |

## Hayashi, §8.2, Truncated Regression Models (pp. 511–517)

| Source | Claim | Lean |
| --- | --- | --- |
| (8.2.2), p. 512 | `f(y \| y > c) = f(y)/Prob(y > c)` on `(c, ∞)` | `tn_cond_eq_withDensity` (normal case), `tn_hasLaw_cond` |
| (8.2.3), p. 512 | `E(y \| y > c) = μ₀ + σ₀λ(v)` | `tn_mean_Ioi`, `tn_hayashi_8_2_3` |
| (8.2.4), p. 512 | `Var(y \| y > c) = σ₀²{1 − λ(v)[λ(v) − v]}` | `tn_var_Ioi`, `tn_hayashi_8_2_3` |
| p. 512 | `v = (c − μ₀)/σ₀`, `λ(v) = φ(v)/(1 − Φ(v))` | `millsUpper` |
| p. 513 | `λ` convex, asymptotes to `v` (`v → ∞`) and to `0` (`v → −∞`), `0 < λ' < 1` | `mills_upper_convexOn`, `mills_upper_sub_tendsto`, `mills_upper_tendsto_atBot`, `mills_upper_deriv_bounds` |
| (8.2.5), p. 513 | `λ'(v) = λ(v)(λ(v) − v)` | `mills_hasDerivAt_upper` |
| (8.2.6)–(8.2.8), p. 513 | conditional moments given `x`; selection on `x` | the Hayashi Ch 8 project's (instances of `tn_mean_Ioi`, `tn_var_Ioi` with `μ₀ = x'β₀`) |
| RQ 8.2.1, p. 517 | `E(y² \| x, in sample) = γ⁻²[1 + λγc + (x'δ)² + λx'δ]` | `tn_second_moment_Ioi` (`σ² + μ² + σλ(c + μ)`, the same expression with `γ = 1/σ`, `δ = β/σ`) |
| (8.2.9)–(8.2.18), RQ 8.2.2, fns 3–5 | likelihood, score, Hessian, GMM | Hayashi Ch 8 project |

## Conditioning on independent information (module `CondExpIndep`)

Mathlib v4.34.0 has only `condExp_indep_eq` (`E[f | m₂] = E[f]` for `f` measurable for a
σ-algebra independent of `m₂`); the conditional version is new here.

| Source | Claim | Lean |
| --- | --- | --- |
| Hayashi, p. 12 (used in (1.1.15)) | `σ(f) ∨ m₁ ⟂ m₂` ⇒ `E[f \| m₁ ∨ m₂] = E[f \| m₁]` | `cei_condExp_sup_indep_eq` (any Banach space; tools `cei_isPiSystem_inter`, `cei_sup_eq_generateFrom`, `cei_setIntegral_inter`) |
| Hayashi (1.1.15), lines 1–2, p. 12; Hansen (4.4), first equality, p. 100 | random sample: `E[h \| X₁, …, Xₙ] = E[h \| Xᵢ]` for `h` a function of `(yᵢ, xᵢ)` | `cei_condExp_sample`; with further independent information `cei_condExp_sample_sup` |
| Hayashi RQ 1.1.2, p. 13 (last line of (1.1.15)); Hansen p. 102 | `E(εᵢεⱼ \| X) = E(εᵢ \| xᵢ)E(εⱼ \| xⱼ)`, `i ≠ j` | `cei_condExp_mul_sample` (the book's hint is the proof); integrability `cei_integrable_mul_sample`; the review question is the Hayashi Ch 1 project's `review_1_1_2` |
| Hayashi (1.1.16)–(1.1.17); Hansen (4.8), p. 102 | `E(εᵢ \| X) = 0`, `E(εᵢεⱼ \| X) = 0`, `E(εᵢ² \| X) = E(εᵢ² \| xᵢ)`: `D` diagonal | `cei_sample_errors`; vector errors `εᵢₘ` (Hayashi Anal. Ex. 4.3(b), 5.1(c)) `cei_sample_errors_vec` |
| — | non-vacuity: coordinates of a product measure are an independent sample | `cei_instance` |

## Not formalised

| Item | Status |
| --- | --- |
| Hansen, Theorem 11.11, and Theorem 11.12 for general `m` | not formalised in F3 (needs a.s. invertibility of a Wishart matrix and the conditional argument of Theorem 11.11); Theorem 11.10, `Ȳ ⟂ Σ̂` and the `m = 1` case of 11.12 are proved |
| densities of `t`, `F`, noncentral `F` | not formalised (corrections, departure 3); the noncentral `χ²_k(λ)` density (28.37) is `ncm_density` |
| "a log-concave density has a log-concave distribution function" (Hansen, p. 816) | not formalised in general; the normal case is `mills_logCdf_strictConcaveOn` |
| James–Stein risk (Hansen Thm 28.12) | Hansen Ch 28 project (uses `stein_coord`) |
| deferred results of proposal decision 6 | none falls in F3 |
