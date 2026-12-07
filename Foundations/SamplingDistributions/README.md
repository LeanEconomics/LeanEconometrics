# F3 Sampling Distributions, in Lean

This is the `Foundations/SamplingDistributions` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It is the
shared layer of exact sampling distributions for the formalisations of Bruce E. Hansen,
*Econometrics* (Princeton University Press, 2022; cited by the manuscript's pages) and Fumio
Hayashi, *Econometrics* (Princeton University Press, 2000). Run the commands below from this
directory. [Return to the library index](../../README.md).

The project builds the chi-squared, Student `t`, `F`, noncentral chi-squared and noncentral `F`
laws on top of Mathlib's gamma and Gaussian measures; the distribution of Gaussian quadratic forms
in idempotent matrices and Cochran's independence theorem, which carry the exact normal theory of
least squares (Hansen §§5.3–5.13, Hayashi §1.4); the quantile function, the probability integral
transform and critical values (Hansen Chs 9 and 24); the calculus of the normal distribution
function `Φ`, truncated-normal moments and the Mills-ratio inequalities behind probit, Tobit,
truncated regression and Heckman's model (Hansen Chs 25 and 27, Hayashi §§8.1–8.3); the
conditional distributions of jointly Gaussian vectors (Hansen Theorem 5.3.8); Stein's lemma
(Hansen Ch 28); the Wishart law, the normal sample covariance and Hotelling's statistic
(Hansen §11.17); and the conditional independence lemma `E[f | m₁ ∨ m₂] = E[f | m₁]`
for independent information with its random-sample corollaries. Statements are about random
variables with given laws (`HasLaw`) on an arbitrary
probability space, with vector-valued Gaussians from Mathlib's `stdGaussian` and
`multivariateGaussian` on finite index types; the chapter projects state the books' numbered
results as corollaries. Five printed errors are corrected, with Lean counterexamples where the
claim is false: Hayashi's footnote 16 (the chi-squared law of `x'Ax` needs `A` symmetric),
Hansen's definition of the quantile on p. 792, Hansen's Definition 11.2 (the Wishart law needs a
zero mean), the scaling in Hansen's Theorem 11.12 (`T² ~ m(n − 1)/(n − m) F(m, n − m)`, not
`m/((n − m)(n − 1)) F(m, n − m)`), and a slip in the proof of Theorem 11.11, as recorded in
[corrections](docs/corrections.md). Hansen's Theorem 11.11 and Theorem 11.12 for `m > 1` are not
formalised; the densities of `t` and `F` are not derived (the noncentral chi-squared density
(28.37) is). The project depends on F1
`MatrixAlgebra`. The library contains **278 theorems**.

* **Chi-squared laws** (Hansen §5.3, Ex 5.1; Hayashi §1.4): `χ²ₖ = Γ(k/2, 1/2)` (`chiSq`);
  uniqueness of laws from moment generating functions on an interval (`chisq_ext_of_mgf`); the
  gamma integrals, mgf, mean and variance (`chisq_gamma_rpow_exp`, `chisq_mgf_gammaMeasure`,
  `chisq_gamma_mean_variance`); additivity (`chisq_gamma_add`, `chisq_add`); sums of squared
  independent normals (`chisq_sq_gaussian`, `chisq_hasLaw_sum_sq`); mean `k`, variance `2k`
  (`chisq_mean_variance`); support and no atoms (`chisq_ae_pos`, `chisq_singleton`).
* **Gaussian quadratic forms** (Hansen Thms 5.2, 5.3.2–5.3.5, Exs 5.2–5.3; Hayashi (1.4.2), fns
  16 and 19): coordinates (`gq_coord`), `Z'Z ~ χ²ₖ` (`gq_normSq`), orthogonal invariance
  (`gq_orthogonal_invariance`, `gq_orthogonal_scaled`), affine maps (`gq_affine`), whitening
  (`gq_whitening`), `Z'AZ ~ χ²_{rank A}` (`gq_quadForm_idempotent`, `gq_quadForm_scaled`) and its
  printed form refuted (`gq_fn16_printed_false`), `(X − μ)'Σ⁻¹(X − μ) ~ χ²ₖ` (`gq_mahalanobis`),
  independence of uncorrelated linear maps (`gq_indepFun_of_adjoint`, `gq_indepFun_mulVec`),
  Cochran (`gq_cochran_indep`) and `LZ ⟂ Z'AZ` (`gq_linear_quad_indep`,
  `gq_linear_quad_indep_scaled`).
* **Student t and F** (Hansen Thm 5.3.7; Hayashi fn 15, Prop 1.4, RQ 1.4.5): the laws as
  pushforwards (`studentT`, `fDist`, `tf_hasLaw_studentT`, `tf_hasLaw_fDist`), symmetry
  (`tf_studentT_map_neg`), `t² ~ F(1, m)` (`tf_studentT_sq`), `1/F ~ F(m₂, m₁)`
  (`tf_fDist_map_inv`), no atoms (`tf_studentT_singleton`, `tf_fDist_singleton`).
* **Noncentral laws** (Hansen Thm 5.3.6, §9.22): `χ²ₖ(λ)` as the law of `‖Z + μ‖²`, well defined
  (`ncChiSq`, `nc_map_shift_eq`, `nc_hasLaw`), the central case (`nc_zero`), mean `k + λ`
  (`nc_mean`), `X'Σ⁻¹X ~ χ²ₖ(μ'Σ⁻¹μ)` (`nc_quadForm_multivariateGaussian`), stochastic
  monotonicity in `λ` and monotone local power (`nc_mono`, `nc_power_mono`), noncentral `F`
  (`ncFDist`, `nc_hasLaw_ncFDist`).
* **The noncentral chi-squared law as a Poisson mixture** (Hansen (28.37), Thm 28.16, §28.32,
  pp. 918–919): the exponential tilt of `N(a, 1)` by `e^{tx²}` (`ncm_tilt`, `ncm_tilt_moments`),
  the moment generating function `(1 − 2t)^{−k/2}e^{λt/(1 − 2t)}` (`ncm_mgf`, with
  `ncm_pi_mgf`, `ncm_pi_coord`, `ncm_map_sumSq` for independent `N(θᵢ, 1)` coordinates),
  `χ²ₖ(λ) = Σᵢ e^{−λ/2}(λ/2)ⁱ/i! χ²_{k+2i}` (`ncm_eq_mix`), the distribution function and
  density series (`ncm_cdf`, `ncm_hasSum_apply`, `ncmDens`, `ncm_density`), Theorem 28.16 at
  the level of laws (`ncm_withDensity_id`) and positivity on `(0, c)` (`ncm_Ioo_pos`).
* **Quantile functions** (Hansen §§24.4, 24.12, Ex 5.8): `q_τ = inf {x : F x ≥ τ}` (`quantile`),
  the Galois connection (`quantile_le_iff`), monotonicity and left continuity (`quantile_mono`,
  `quantile_leftContinuous`), `F(q_τ) = τ` and uniqueness (`cdf_quantile_eq`,
  `quantile_eq_of_cdf_eq`), the probability integral transform and its inverse (`quantile_pit`,
  `quantile_inverse_pit`), symmetric laws (`quantile_cdf_neg`), critical values
  (`quantile_upper_tail`, `quantile_two_sided`) and Hansen's printed definition refuted
  (`quantile_printed_def_false`).
* **Critical values** (Hansen Thms 5.9–5.13, 9.11; Hayashi pp. 37, 42): continuity and strict
  increase of the `χ²`, `t` and `F` distribution functions (`cv_chiSq_continuous`,
  `cv_studentT_cdf_lt`, …), existence and uniqueness of their quantiles (`cv_chiSq_quantile`,
  `cv_studentT_quantile`, `cv_fDist_quantile`) and the sizes of the tests (`cv_chiSq_critical`,
  `cv_fDist_critical`, `cv_studentT_critical`).
* **The normal distribution function** (Hansen §5.2): `φ` and `Φ` (`normPDF`, `normCDF`),
  `φ' = −xφ` (`ncdf_hasDerivAt_pdf`), `Φ' = φ` (`ncdf_hasDerivAt`), `Φ(−x) = 1 − Φ(x)`
  (`ncdf_neg`), `0 < Φ < 1` (`ncdf_pos`, `ncdf_lt_one`), the partial moments
  `∫_c^∞ xφ = φ(c)` and `∫_c^∞ x²φ = cφ(c) + 1 − Φ(c)` (`ncdf_integral_Ioi_mul`,
  `ncdf_integral_Ioi_sq`), and the two inverse Mills ratios (`millsLower`, `millsUpper`).
* **Truncated normals** (Hayashi (8.2.2)–(8.2.4), RQ 8.2.1; Hansen (27.2)–(27.3), Exs 27.1–27.2):
  the truncated density (`tn_cond_eq_withDensity`), `E(y | y > c) = μ + σλ(v)` and
  `Var(y | y > c) = σ²{1 − λ(v)[λ(v) − v]}` (`tn_mean_Ioi`, `tn_var_Ioi`, `tn_hayashi_8_2_3`),
  the lower tail (`tn_mean_Iic`, `tn_var_Iic`), the second moment (`tn_second_moment_Ioi`),
  positivity of the truncated variance (`tn_var_factor`, `tn_millsLower_factor`), the censored
  and truncated means and `m* < m < m#` (`tn_censored_mean`, `tn_truncated_mean`,
  `tn_mean_order`).
* **Mills ratios** (Hansen (25.17), Ex 25.6, §25.5; Hayashi (8.2.5), p. 513): `(log Φ)' = λ`,
  `−(log Φ)'' = λ(t + λ) ∈ (0, 1)` (`mills_hasDerivAt_logCdf`, `mills_hasDerivAt_deriv_logCdf`,
  `mills_lower_factor`), `λ' = λ(λ − v)` (`mills_hasDerivAt_upper`), monotonicity and convexity
  (`mills_lower_strictAnti`, `mills_lower_convexOn`, `mills_upper_convexOn`) via the bounds of
  Birnbaum and Sampford (`mills_upper_le`, `mills_upper_ge_sampford`, `mills_sampford`), the
  asymptotes (`mills_upper_sub_tendsto`, `mills_upper_tendsto_atBot`), `λ(t) ≤ 1 + |t|`
  (`mills_lower_le`), the bound on `−log Φ` (`mills_neg_log_cdf_le`) and the log-concavity of `Φ`
  (`mills_logCdf_strictConcaveOn`).
* **Gaussian conditioning** (Hansen Thm 5.3.8, §5.4; Hayashi RQ 1.1.4): `Y − Σ_YX Σ_XX⁻¹ X ⟂ X`
  (`gc_indep`), its law (`gc_resid_law`, `gc_resid_mean`, `gc_resid_cov`), the conditional law
  `condDistrib Y X` (`gc_condDistrib`) and conditional mean (`gc_condExp`), and the bivariate case
  with correlation `ρ` (`gc_biv_condDistrib`, `gc_biv_rho`, `gc_biv_condExp`).
* **Stein's lemma** (for Hansen Thm 28.12): `E[(Z − μ)g(Z)] = σ²E[g'(Z)]` (`stein_scalar`), its
  coordinate and divergence forms for `N(μ, σ²I)` with derivatives needed only almost everywhere
  in the other coordinates (`stein_coord`, `stein_div`).
* **Wishart and Hotelling** (Hansen §11.17): `W_m(n, Σ)` (`wishart`), `W₁(n, σ²) = σ²χ²ₙ`
  (`wish_one`), scaling and reindexing (`wish_smul`, `wish_reindex`), Theorem 11.10
  `Σ̂ ~ W_m(n − 1, Σ/(n − 1))` (`wish_sampleCov`), `Ȳ ⟂ Σ̂` (`wish_mean_indep`), Theorem 11.12
  at `m = 1` (`wish_hotelling_one`), and the printed Definition 11.2 and Theorem 11.12 refuted
  (`wish_def_printed_false`, `wish_hotelling_printed_false`).
* **Conditioning on independent information** (Hayashi (1.1.15)–(1.1.17), RQ 1.1.2, Analytical
  Exercises 4.3(b) and 5.1(c); Hansen (4.4), (4.8)): `E[f | m₁ ∨ m₂] = E[f | m₁]` when
  `σ(f) ∨ m₁` is independent of `m₂`, for Banach-valued `f` (`cei_condExp_sup_indep_eq`, via
  the π-system factorisation `cei_setIntegral_inter`); for an independent sample with
  `Xᵢ = φ(Dᵢ)`, `E[h | X₁, …, Xₙ] = E[h | Xᵢ]` for `h` a function of `Dᵢ`
  (`cei_condExp_sample`, `cei_condExp_sample_sup`), `E[UV | X] = E[U | Xᵢ]E[V | Xⱼ]` for
  `i ≠ j` (`cei_condExp_mul_sample`), the scalar and vector error moments
  (`cei_sample_errors`, `cei_sample_errors_vec`) and a product-measure instance
  (`cei_instance`).

All names are in the namespace `Econometrics.SamplingDistributions`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [ChiSquared](EMFSamplingDistributions/ChiSquared.lean) | 21 | Gamma integrals and mgf, uniqueness from mgfs, `χ²ₖ`, additivity, sums of squares, moments (Hansen §5.3, pp. 140–141, Ex 5.1; Hayashi §1.4) |
| [GaussianQuadratic](EMFSamplingDistributions/GaussianQuadratic.lean) | 20 | Gaussian vectors, affine maps, `Z'AZ`, Mahalanobis form, independence, Cochran (Hansen Thms 5.2, 5.3.2–5.3.5, Exs 5.2–5.3; Hayashi pp. 34–41) |
| [StudentF](EMFSamplingDistributions/StudentF.lean) | 10 | `t` and `F` laws, symmetry, `t² ~ F(1, m)`, `1/F`, no atoms (Hansen Thm 5.3.7; Hayashi fn 15, Prop 1.4, RQ 1.4.5) |
| [Noncentral](EMFSamplingDistributions/Noncentral.lean) | 15 | Noncentral `χ²` and `F`, rotation invariance, mean, Theorem 5.3.6, monotonicity in `λ` (Hansen Thm 5.3.6, §9.22, pp. 249–250) |
| [NoncentralMixture](EMFSamplingDistributions/NoncentralMixture.lean) | 27 | Gaussian tilt, mgf of `χ²ₖ(λ)`, Poisson mixture, distribution function and density (28.37), Theorem 28.16 as laws (Hansen §28.32, pp. 918–919) |
| [Quantile](EMFSamplingDistributions/Quantile.lean) | 17 | Quantile function, Galois connection, probability integral transform, critical values (Hansen §§24.4, 24.12, Ex 5.8) |
| [CriticalValues](EMFSamplingDistributions/CriticalValues.lean) | 19 | Continuity, strict increase, quantiles and critical values of `χ²`, `t`, `F` (Hansen Thms 5.9–5.13, 9.11; Hayashi pp. 37, 42) |
| [NormalCdf](EMFSamplingDistributions/NormalCdf.lean) | 32 | `φ`, `Φ`, their derivatives, symmetry and limits, partial moments, the inverse Mills ratios (Hansen §5.2, (25.17), (27.3); Hayashi p. 512) |
| [TruncatedNormal](EMFSamplingDistributions/TruncatedNormal.lean) | 29 | Truncated density, mean, variance and second moment, both tails, censored and truncated means (Hayashi (8.2.2)–(8.2.4), RQ 8.2.1; Hansen (27.2)–(27.3), Exs 27.1–27.2) |
| [MillsRatio](EMFSamplingDistributions/MillsRatio.lean) | 22 | Derivatives, bounds, monotonicity and convexity of the Mills ratios, the bound on `−log Φ`, log-concavity of `Φ` (Hansen (25.17), Ex 25.6; Hayashi (8.2.5), p. 513) |
| [GaussianConditioning](EMFSamplingDistributions/GaussianConditioning.lean) | 20 | Conditional laws and means of jointly Gaussian vectors, the bivariate case (Hansen Thm 5.3.8, §5.4; Hayashi RQ 1.1.4) |
| [SteinLemma](EMFSamplingDistributions/SteinLemma.lean) | 7 | Stein's lemma, scalar, coordinate and divergence forms (for Hansen Thm 28.12) |
| [Wishart](EMFSamplingDistributions/Wishart.lean) | 28 | Wishart law, Theorem 11.10, `Ȳ ⟂ Σ̂`, Hotelling at `m = 1`, Definition 11.2 and Theorem 11.12 as printed refuted (Hansen §11.17, pp. 328–330) |
| [CondExpIndep](EMFSamplingDistributions/CondExpIndep.lean) | 11 | `E[f \| m₁ ∨ m₂] = E[f \| m₁]` for independent information; random-sample conditioning `E[h \| X₁, …, Xₙ] = E[h \| Xᵢ]`, `E[UV \| X] = E[U \| Xᵢ]E[V \| Xⱼ]` and the error moments (Hayashi (1.1.15), RQ 1.1.2; Hansen (4.4), (4.8)) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
