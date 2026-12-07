# Corrections and departures: F3 Sampling Distributions

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages) and Fumio
Hayashi, *Econometrics* (Princeton University Press, 2000). Lean names are relative to
`Econometrics.SamplingDistributions`. Every book item is located in the
[source map](source-map.md).

## Printed errors

1. **Hayashi, p. 37, footnote 16.** "If `x ~ N(0, Iₙ)` and `A` is idempotent, then `x'Ax` has a
   chi-squared distribution with degrees of freedom equal to the rank of `A`." (read from the page
   image). Without symmetry the claim is false: `A = [1 1; 0 0]` is idempotent of rank `1`, yet
   `x'Ax = x₁² + x₁x₂` is negative with positive probability (for example when `0 < x₁ < 1` and
   `x₂ < −1`), so it has no chi-squared law of any degrees of freedom
   (`gq_fn16_printed_false`). The corrected statement, for symmetric idempotent `A` of rank
   `r ≥ 1`, is `gq_quadForm_idempotent`. Hayashi applies the footnote only to the annihilator `M`,
   which is symmetric, so Proposition 1.3 is unaffected. (Hansen's own use, the proof of
   Theorem 5.7, is with the symmetric `M`.)

2. **Hansen, §24.4, p. 792, the definition of the quantile.** "For `τ ∈ [0, 1]` the `τ`th quantile
   `q_τ` of `Y` is defined as the value such that `P[Y ≤ q_τ] = τ`." Such a value need not exist,
   and need not be unique: for `Y = 0` no `q` has `P(Y ≤ q) = 1/2`, and every `q < 0` solves
   `P(Y ≤ q) = 0` (`quantile_printed_def_false`). The corrected definition is the generalised
   inverse `q_τ = inf {x : F(x) ≥ τ}` (`quantile`), for `0 < τ < 1`. It always satisfies
   `F(q_τ) ≥ τ` (`quantile_le_cdf`) and the Galois connection `q_τ ≤ x ↔ τ ≤ F(x)`
   (`quantile_le_iff`). It solves the book's equation `F(q_τ) = τ` when `F` is continuous
   (`cdf_quantile_eq`), and it is the only solution when `F` is strictly increasing to the left of
   it (`quantile_eq_of_cdf_eq`). Both conditions hold for `χ²`, `t` and `F` laws
   (`cv_chiSq_quantile`, `cv_studentT_quantile`, `cv_fDist_quantile`). The endpoints `τ = 0, 1`
   are excluded: for an unbounded support (e.g. the normal) the book's equation has no solution
   there.

3. **Hansen, §11.17, p. 329, Definition 11.2.** "If `n × m` `Y ∼ N(µ, Iₙ ⊗ Σ)` then `W = Y'Y` is
   distributed Wishart with `n` degrees of freedom and covariance matrix `Σ`." With a nonzero mean
   `Y'Y` is a *noncentral* Wishart matrix, and the remark that follows ("If `W ∼ W₁(n, σ²)` then
   `W ∼ σ²χ²ₙ`") fails: for `n = m = 1`, `Σ = 1`, `µ = 1`, `E[Y²] = 2` while `E[χ²₁] = 1`, so `Y²` is
   not `χ²₁` (`wish_def_printed_false`). The definition needs `µ = 0`; that is the definition used
   (`wishart`), and with it the remark holds (`wish_one`). Hansen's own use (Theorem 11.10) is with
   centred data, so his results are unaffected.

4. **Hansen, §11.17, p. 330, Theorem 11.12 (Hotelling's `T²`).** Printed:
   `T² ∼ m/((n − m)(n − 1)) F(m, n − m)`. Correct: `T² ∼ m(n − 1)/(n − m) F(m, n − m)`. The two
   constants differ by the factor `(n − 1)²` and agree only when `n = 2`
   (`wish_hotelling_constants`). At `m = 1` the correct statement is `T² ~ F(1, n − 1)`
   (`wish_hotelling_one`, the square of the `t` statistic), and the printed one is refuted for every
   `n ≥ 3` (`wish_hotelling_printed_false`: a law and its rescaling by `(n − 1)⁻² < 1` have
   different distribution functions, the `F` distribution function being strictly increasing on
   `(0, ∞)`). Also in the theorem and its proof: the hypothesis
   "`Y ∼ N(µ, Σ)`" should read "`Y₁, …, Yₙ` independent `N(µ, Σ)`, `n > m`"; the middle line of the
   proof writes `(Ȳ − Σ)` for `(Ȳ − µ)`; and its last line `n(n − 1) χ²_{n−m}/χ²_m` should be
   `(n/(n − 1)) χ²_{n−m}/χ²_m` (from Theorem 11.11 with `W = (n − 1)Σ̂` and `(Ȳ − µ)'Σ⁻¹(Ȳ − µ) ∼
   χ²_m/n`), which gives the corrected constant. The general-`m` theorem is not formalised (it needs
   Theorem 11.11, see the source map).

5. **Hansen, §11.17, p. 329, proof of Theorem 11.11.** `M₂ = I_{m−1} − Y₂(Y₂'Y₂)⁻¹Y₂'` should be
   `Iₙ − Y₂(Y₂'Y₂)⁻¹Y₂'` (an `n × n` annihilator), and the theorem needs `n ≥ m` for `W` to be
   invertible (almost surely). The statement itself, `(α'W⁻¹α)⁻¹ ∼ χ²_{n−m+1}/(α'Σ⁻¹α)`, is correct
   (checked by hand; `m = 1` reduces to `wish_one`). Not formalised.

Checked and correct as printed: Hansen, Theorems 5.2, 5.3.4–5.3.7 (`gq_affine`, `gq_normSq`,
`gq_mahalanobis`, `nc_quadForm_multivariateGaussian`, `tf_hasLaw_studentT`) and Exercises 5.1–5.3
(`chisq_mean_variance`, `gq_orthogonal_scaled`, `gq_whitening`); Hansen, p. 250, monotonicity of
the local power in `λ` (`nc_power_mono`); Hayashi, footnotes 15 and 19 (`tf_hasLaw_studentT`,
`gq_mahalanobis`) and Review Question 1.4.5 (`tf_studentT_sq`). The printed errors listed in the
surveys for Hansen Chapters 5, 9 and 24 (the information matrix (5.20), the cross-reference to
Theorem 5.3.7 in §5.4, the uniqueness claims of Theorems 24.1–24.2, and others) concern results
of those chapters, not F3 facts, and are left to the chapter projects.

Pass 2, checked and correct as printed: Hansen, Theorem 5.3.8 (`gc_condDistrib`; the survey's
item that §5.4, p. 142, cites "Theorem 5.3.7" for the conditional-normal result, which is Theorem
5.3.8, is a cross-reference slip in the Ch 5 text); Hansen, (25.17) and the bound on `|log Φ|` in
the proof of Theorem 25.2, p. 826 (`mills_lower_le`, `mills_neg_log_cdf_le`), Exercise 25.6
(`mills_hasDerivAt_logCdf`, `mills_hasDerivAt_deriv_logCdf`), `H_probit > 0` (p. 816,
`mills_lower_factor`), (27.2)–(27.3) and `m* ≤ m ≤ m#` (`tn_censored_mean`, `tn_truncated_mean`,
`tn_mean_order`), `λ' < 0` (p. 858, `mills_lower_strictAnti`), Theorem 11.10 (`wish_sampleCov`) and the
remark `W₁(n, σ²) = σ²χ²ₙ` (`wish_one`); Hayashi, (8.2.2)–(8.2.5) and the claims on p. 513 that
`λ` is convex, asymptotes to `v` and to `0`, and has `0 < λ' < 1` (read from the page images;
`tn_cond_eq_withDensity`, `tn_mean_Ioi`, `tn_var_Ioi`, `mills_hasDerivAt_upper`,
`mills_upper_convexOn`, `mills_upper_sub_tendsto`, `mills_upper_tendsto_atBot`,
`mills_upper_deriv_bounds`), Review Question 8.2.1 (`tn_second_moment_Ioi`) and the hint to Review
Question 1.1.4 (`gc_biv_condExp`, `gc_biv_condDistrib`). The other printed errors in the surveys
for Hansen Chapters 25, 27, 28 and Hayashi Chapter 8 (Chamberlain's logit, the Heckman density on
p. 864, the James–Stein proof series on p. 919, Hayashi's footnote 3, and others) concern those
chapters' own results and are left to the chapter projects.

## Departures

1. **`χ²₀` and degenerate quadratic forms.** `chiSq k` is defined, as the task specifies, by
   Mathlib's `gammaMeasure (k/2) (1/2)`. With Mathlib's convention `Γ(0) = 0` the case `k = 0` is
   the zero measure, not the point mass at `0`. Every result therefore assumes `k ≥ 1`
   (`chisq_isProbabilityMeasure`), the quadratic-form theorem assumes `rank A ≥ 1`
   (`gq_quadForm_idempotent`), and `gq_normSq` assumes a nonempty index type. The excluded case
   `A = 0` is trivial (`Z'AZ = 0`).

2. **Laws are identified through moment generating functions on an interval.** Mathlib's
   uniqueness theorem (`Measure.ext_of_complexMGF_eq`) requires equal complex moment generating
   functions everywhere; for gamma laws the real transform is finite only for `t < r`.
   `chisq_ext_of_mgf` proves uniqueness from equality on `(−δ, δ)` by analytic
   continuation of the complex transform to the imaginary axis; all chi-squared laws are then
   identified from `mgf`s.

3. **Densities.** The `t`, `F`, noncentral `χ²` and noncentral `F` laws are defined as pushforwards
   of product laws, which is how both books introduce them (Hansen, Theorem 5.3.7; Hayashi,
   footnote 15 and the proof of Proposition 1.4). Their densities, and the density of
   `N(μ, Σ)` (Hansen, p. 141), are not derived; every property the chapters use (symmetry,
   `t² ~ F(1, m)`, `1/F ~ F`, continuity and strict increase of the distribution function,
   existence and uniqueness of quantiles, critical values, the mean of `χ²ₖ(λ)` and monotonicity
   in `λ`) is proved directly from the definitions. The exception is the noncentral `χ²ₖ(λ)`:
   its Poisson-mixture form, distribution function and density (Hansen (28.37)) are derived
   from the definition through moment generating functions (`ncm_eq_mix`, `ncm_cdf`,
   `ncm_density`).

4. **The noncentral chi-squared law** is defined with the shift `√λ e₁` in `ℝᵏ` (`ncChiSq`);
   `nc_hasLaw` shows that the law of `‖Z + μ‖²` is `ncChiSq k ‖μ‖²` for every shift `μ`, on every
   `k`-dimensional coordinate space, so the definition is the book's. For `λ < 0` the definition
   gives `ncChiSq k 0` (`√λ = 0`).

5. **Hansen, Exercise 5.8, p. 154** assumes a density symmetric about zero. `quantile_cdf_neg`
   assumes only that the law is symmetric (`μ.map (−·) = μ`) and has no atoms, which covers every
   symmetric density.

6. **Hayashi, p. 37, footnote 18** ("if `x` and `y` are independent then so are `f(x)` and `g(y)`")
   needs measurable `f` and `g`; this is Mathlib's `IndepFun.comp`, which assumes it.

7. **Conditioning on `X`.** Hayashi's and Hansen's normal-theory statements are conditional on the
   regressors. F3 states them for a random vector on an arbitrary probability space; the chapter
   projects apply them with the conditional law (or with `X` fixed), as in Hayashi's own remark
   (p. 34) that the conditional law `N(0, σ²Iₙ)` does not depend on `X`.

8. **Quantiles outside `(0, 1)`.** `quantile F τ` is Lean's `sInf` of an empty or unbounded set
   when `τ ∉ (0, 1)`, a junk value; every quantile result assumes `0 < τ < 1`, and the inverse
   probability integral transform (`quantile_inverse_pit`) uses that `U ∈ (0, 1)` almost surely.

9. **Gaussian conditioning** (Hansen, Theorem 5.3.8). The conditional law is Mathlib's
   `condDistrib`, identified for almost every `x` (`gc_condDistrib`), with the "usable form"
   `Y − Σ_YX Σ_XX⁻¹ X ⟂ X` and its law as separate theorems. Only `Σ_XX > 0` is assumed; Hansen's
   `Σ_YY > 0` is needed only for the second line `X | Y`, which is the same theorem with the roles
   exchanged. The `condDistrib` statements assume `X`, `Y` measurable (Mathlib's `condDistrib`
   lemma does), and the joint Gaussianity is `HasGaussianLaw` of the pair. Means are Bochner
   integrals `E[X]`, covariances the matrices of coordinate covariances (`gcCov`).

10. **Truncated normal moments** are stated for the law `N(µ, σ²)` conditioned on `(c, ∞)` or
    `(−∞, c]` (Mathlib's `cond`), with a random-variable form for measurable `Y`
    (`tn_hasLaw_cond`, `tn_hayashi_8_2_3`). Hayashi's and Hansen's statements conditional on
    regressors (`E(y | x, t in sample)`, (8.2.6)–(8.2.8); `m#(X)`) are these with `µ = x'β`; the
    conditional-on-`x` versions are the chapter projects'. Hansen's and Hayashi's inverse Mills
    ratios are different functions: Hansen's `λ = φ/Φ` (`millsLower`), Hayashi's
    `λ = φ/(1 − Φ)` (`millsUpper`), with `millsUpper v = millsLower (−v)` (`ncdf_millsUpper_eq`).

11. **Log-concavity.** Hansen (p. 816) argues `H_probit > 0` from "a log-concave density has a
    log-concave distribution function" (Prékopa). The general fact is not formalised; the normal
    case is proved directly, with the stronger bounds `0 < λ(t)(t + λ(t)) < 1`
    (`mills_lower_factor`) and strict log-concavity of `Φ` (`mills_logCdf_strictConcaveOn`). The
    convexity of the Mills ratio rests on Sampford's inequality (`mills_sampford`), proved from
    Sampford's lower bound `λ(v) ≥ (3v + √(v² + 8))/4` (`mills_upper_ge_sampford`), and
    `λ(t) ≤ 1 + |t|` from Birnbaum's upper bound (`mills_upper_le`); both by comparing the tail
    `1 − Φ` with an explicit function whose difference is monotone and vanishes at infinity.

12. **Stein's lemma.** The scalar lemma assumes `g` differentiable everywhere with `g'(Z)`, `g(Z)`
    and `(Z − µ)g(Z)` integrable (the classical statement assumes absolute continuity and
    `E|g'(Z)| < ∞` and derives the rest). The multivariate lemma is for `N(µ, σ²I)` on `ℝⁿ⁺¹`
    written as the product of its coordinate laws, and asks differentiability of the `i`-th
    sections only for almost every value of the other coordinates, which covers the James–Stein
    function `x/‖x‖²` (`stein_coord`, `stein_div`). Hansen states no Stein lemma (Theorem 28.12 is
    deferred to *Probability and Statistics for Economists*, Theorem 15.3).

13. **Wishart.** An `n × m` matrix with independent `N(µ, Σ)` rows is a vector in
    `EuclideanSpace ℝ (rows × columns)` with law `multivariateGaussian (vec µ) (Iₙ ⊗ Σ)`
    (Hansen's `vec(Y')`); `W_m(n, Σ)` is a measure on `Matrix c c ℝ` with an arbitrary finite row
    index (`wish_reindex` shows only the number of rows matters). `Σ` is assumed positive
    semidefinite only. Hotelling's statistic is `n(Ȳ − µ)'Σ̂⁻¹(Ȳ − µ)` with Mathlib's matrix
    inverse (`wishHotelling`); Theorem 11.12 is proved for `m = 1`, where `Σ̂⁻¹ = 1/s²`
    (`wish_hotelling_fin_one`).

