# F4 Asymptotics, in Lean

This is the `Foundations/Asymptotics` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It is the
shared large-sample layer for the formalisations of Bruce E. Hansen, *Econometrics* (Princeton
University Press, 2022; cited by the manuscript's pages) and Fumio Hayashi, *Econometrics*
(Princeton University Press, 2000). Run the commands below from this directory.
[Return to the library index](../../README.md).

It covers Hansen's Definitions 1.1–1.2 and all of Chapter 6 (A Review of Large Sample
Asymptotics, pp. 156–161), Hayashi's §2.1 (Review of Limit Theorems, pp. 88–97) with its review
questions and Analytical Exercises 1–2, Hayashi's Appendix 2.A (asymptotics with fixed regressors,
p. 165) and the Lindeberg–Feller parts of §2.12 (time regressions, pp. 160–162). It defines the
one `RandomSample` structure (an i.i.d. sequence, the hypothesis shape of Mathlib's strong law)
used by every later project, with a proved instance for every law; relates the modes of
convergence for random vectors in `EuclideanSpace ℝ ι` and random matrices, and proves that
Hansen's cdf definition of convergence in distribution agrees with weak convergence for real
variables (and is implied by it for vectors); proves the laws of large numbers for vectors, matrices and sample second moments, the
iid multivariate central limit theorem with a possibly singular covariance matrix, the
Lindeberg–Feller central limit theorem for triangular arrays (scalar and multivariate, by
characteristic functions) with Hansen's heterogeneous CLTs (Theorems 6.4–6.5, Lyapunov's
condition), a CLT for weighted sums of i.i.d. errors that covers fixed regressors and the time
regression, the continuous mapping theorems (in probability at a point of continuity, and in
distribution with a null discontinuity set), the plim of inverses, Slutsky's theorem with random
matrices and the Wald quadratic form, the `o_p`/`O_p` calculus, the delta method assuming only
differentiability at the point, the smooth function model, convergence of moments under uniform
integrability, and Hansen's bound `max ‖Yᵢ‖ = o_p(n^{1/r})`. Two printed errors in Hayashi are
corrected with Lean counterexamples: Lemma 2.1 is false without uniform integrability (`zₙ = n`
with probability `1/n`), and the vector mean value theorem used in the proof of Lemma 2.5 is
false (`(cos t, sin t)`); the Lindeberg condition added in Hayashi's Proposition 2.A.1 is shown
to follow from its other assumptions. All departures are recorded in
[corrections](docs/corrections.md); the [source map](docs/source-map.md) lists every item. The
project depends on DynamicProgramming's `StructuralEstimation` (Miao Ch 12) and `LimitTheorems`
(Meyn–Tweedie), and on `EMFMatrixAlgebra` (matrix square roots, Rayleigh bounds). The library
contains **199 theorems**.

* **Random samples** (Hansen Defs 1.1–1.2): `IsSampleFrom`, `RandomSample`, functions of a
  random sample (`RandomSample.comp`), the coordinate process on an infinite product
  (`randomSample_coord`, `randomSample_exists`), sample means (`sampleMean`).
* **Modes of convergence** (Hansen Def 6.1; Hayashi (2.1.1)–(2.1.5), Lemma 2.2, RQs 2.1.1–2.1.2):
  Hansen's and Hayashi's forms of `→p` (`modes_tendstoInMeasure_iff_prob_le`,
  `modes_tendstoInMeasure_iff_gt`), element-by-element convergence of vectors and matrices
  (`modes_tendstoInMeasure_euclidean_iff`, `modes_tendstoInMeasure_matrix_iff`), m.s., a.s. and
  `Lʳ` ⇒ p (`lemma_2_2_a`, `lemma_2_2_b`), d to a constant ⇔ p (`lemma_2_2_c`), the
  quadratic-mean criteria (`modes_tendstoMS_iff_norm_sq`, `modes_tendstoInMeasure_iff_norm_sq_gt`),
  Chebychev's weak law (`modes_chebychev_wlln`).
* **Laws of large numbers** (Hansen Thms 6.1–6.2, Def 6.3; Hayashi p. 95): `theorem_6_1`,
  `theorem_6_2`, `lln_slln`, `lln_Lp`, `IsConsistent`, matrix sample means (`lln_matrix`) and
  sample second and cross moments (`lln_second_moment`, `lln_cross_moment`).
* **Central limit theorem** (Hansen Thm 6.3; Hayashi pp. 91, 96): the covariance matrix and its
  positive semidefiniteness (`covMat`, `clt_covMat_posSemidef`), Cramér–Wold
  (`clt_multivariate_conv_dist`), `theorem_6_3`, `theorem_6_3_hasLaw`.
* **Continuous mapping** (Hansen Thms 6.6–6.7; Hayashi Lemma 2.3, p. 92): `theorem_6_6`,
  `theorem_6_7`, `lemma_2_3_a`, `lemma_2_3_b`, plims of sums, products, quotients and matrix
  products (`cmt_plim_add`, `cmt_plim_mul`, `cmt_plim_div`, `cmt_plimMat_mul`), matrix inverses
  (`cmt_plimMat_inv`).
* **Stochastic order symbols** (Hansen §6.7, Thm 6.11; Hayashi RQ 2.1.4): `IsOpOne`, `IsOp`,
  `Isop`, Hansen's limsup form (`stochorder_isOpOne_iff_limsup`), the six algebra rules
  (`stochorder_isop_add` … `stochorder_isOpOne_mul`), `O_p(aₙ) ⇒ o_p(bₙ)`
  (`stochorder_isop_of_isOp`), `→d ⇒ O_p(1)` (`stochorder_isOpOne_of_tendstoInDistribution`),
  `theorem_6_11`, `theorem_6_11_o`, `√n`-consistency ⇒ consistency
  (`stochorder_tendstoInMeasure_of_sqrt_tendstoInDistribution`).
* **Slutsky with random matrices** (Hayashi Lemma 2.4, (2.1.7)–(2.1.8), RQ 2.1.3): `lemma_2_4_a`
  to `lemma_2_4_d`, `eq_2_1_7`, `eq_2_1_8`, normal limits (`lemma_2_4_c_gaussian`,
  `slutsky_map_multivariateGaussian_mulVecE`), the Wald quadratic form (`slutsky_quadForm`).
* **Delta method and smooth function model** (Hansen Thms 6.8–6.10; Hayashi Lemma 2.5, p. 95):
  `theorem_6_8`, `theorem_6_8_gaussian`, `lemma_2_5`, the false mean value step
  (`lemma_2_5_mvt_false`), the scalar case (`delta_method_real`), `theorem_6_9`, `theorem_6_10`,
  `IsAsymptoticallyNormal`.
* **Convergence of moments** (Hansen Thms 6.12–6.14, Def 6.4; Hayashi Lemma 2.1, Analytical
  Exercise 1): `theorem_6_12`, `AsympUI`, `theorem_6_13`, `theorem_6_14_real`, `theorem_6_14`,
  `lemma_2_1`, `lemma_2_1_printed_false`, `moments_exercise_2_1`.
* **Lindeberg–Feller CLT** (Hansen §6.4; Hayashi App. 2.A): the scalar theorem for triangular
  arrays (`lindeberg_clt`, from the Taylor bound `lindeberg_norm_charFun_sub_le` and the product
  bound `lindeberg_norm_prod_sub_prod_le`), the multivariate theorem (`lindeberg_clt_vector_quad`,
  `lindeberg_clt_vector`) and Lyapunov's condition (`lindv_lindeberg_of_lyapunov`,
  `lyapunov_clt_vector`).
* **Hansen's heterogeneous CLTs** (Hansen Thms 6.4–6.5): `theorem_6_4` with `Vₙ^{−1/2}` and
  `νₙ² = λ_min(Vₙ)` (`lambdaMin`), `theorem_6_5`.
* **Maximum bound** (Hansen Thm 6.15): `maxNorm`, `theorem_6_15`,
  `theorem_6_15_randomSample`, `maxbound_isop`.
* **Distribution functions** (Hansen Def 6.2; Hayashi p. 90): `cdf_tendsto_of_tendsto`,
  `cdf_isTight_of_tendsto`, `cdf_tendsto_iff`, `cdf_tendstoInDistribution_iff`; for vectors
  `cdf_tendsto_of_tendstoInDistribution_euclidean`.
* **Fixed regressors and the time regression** (Hayashi App. 2.A, (2.12.9)–(2.12.11)):
  `fixreg_weighted_clt`, `fixreg_max_norm_le`, `fixreg_sqrt_n_gbar` (Proposition 2.A.1, CLT
  step), `trendWeight`, `eq_2_12_9`, `eq_2_12_10`, `eq_2_12_11`.
* **Independent sequences** (Hansen Exercises 7.19, 8.18, 9.2): `Xₙ →d μ`, `Yₙ →d ν` and
  `Xₙ ⟂ Yₙ` give `(Xₙ, Yₙ) →d μ ⊗ ν` (`indjoint_tendstoInDistribution`,
  `indjoint_tendstoInDistribution_toLp`, by characteristic functions), continuous mapping
  (`indjoint_continuous_comp`), sums and differences (`indjoint_add`, `indjoint_sub`,
  `indjoint_add_conv`), the Gaussian case `N(0, S₁) ∗ N(0, S₂) = N(0, S₁ + S₂)`
  (`indjoint_conv_multivariateGaussian`, `indjoint_add_gaussian`, `indjoint_sub_gaussian`,
  `indjoint_neg_gaussian`), and stacking `(Xₙ', Yₙ')' →d N(0, diag(S₁, S₂))`
  (`indjoint_stack_gaussian`, `indjoint_map_stack_multivariateGaussian`,
  `indjoint_fromBlocks_posSemidef`).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [`RandomSample`](EMFAsymptotics/RandomSample.lean) | 7 | `RandomSample`, sample from `F`, the coordinate instance, sample means (Hansen Defs 1.1–1.2) |
| [`Modes`](EMFAsymptotics/Modes.lean) | 20 | Modes of convergence for vectors and matrices, Lemma 2.2, RQs 2.1.1–2.1.2, Chebychev's WLLN (Hansen §6.2; Hayashi pp. 89–92, 95–97, Anal. Ex. 2) |
| [`LLN`](EMFAsymptotics/LLN.lean) | 10 | Strong and weak laws, `Lʳ` law, matrix and second-moment laws, consistency (Hansen Thms 6.1–6.2, Def 6.3; Hayashi p. 95) |
| [`CLT`](EMFAsymptotics/CLT.lean) | 8 | Covariance matrix, Cramér–Wold, the iid multivariate CLT (Hansen Thm 6.3; Hayashi pp. 91, 96) |
| [`ContinuousMapping`](EMFAsymptotics/ContinuousMapping.lean) | 17 | CMT in probability and in distribution, plim arithmetic, random matrices and inverses (Hansen Thms 6.6–6.7; Hayashi Lemma 2.3) |
| [`StochasticOrder`](EMFAsymptotics/StochasticOrder.lean) | 20 | `o_p`, `O_p`, their algebra, tightness, Theorem 6.11, RQ 2.1.4 (Hansen §6.7) |
| [`Slutsky`](EMFAsymptotics/Slutsky.lean) | 18 | Slutsky with random matrices, linear images of normals, quadratic forms (Hayashi Lemma 2.4, (2.1.7)–(2.1.8), RQ 2.1.3) |
| [`DeltaMethod`](EMFAsymptotics/DeltaMethod.lean) | 9 | Delta method, smooth function model, CAN (Hansen Thms 6.8–6.10; Hayashi Lemma 2.5, p. 95) |
| [`Moments`](EMFAsymptotics/Moments.lean) | 17 | Fatou in distribution, uniform integrability, convergence of moments, Lemma 2.1 corrected and refuted, Anal. Ex. 1 (Hansen Thms 6.12–6.14, Def 6.4) |
| [`Lindeberg`](EMFAsymptotics/Lindeberg.lean) | 8 | The scalar Lindeberg–Feller CLT for triangular arrays (Hansen §6.4; Hayashi App. 2.A) |
| [`LindebergVector`](EMFAsymptotics/LindebergVector.lean) | 11 | The multivariate Lindeberg–Feller CLT, Lyapunov's condition (Hansen §6.4) |
| [`HeterogeneousCLT`](EMFAsymptotics/HeterogeneousCLT.lean) | 10 | `λ_min`, `V^{−1/2}`, Hansen Theorems 6.4–6.5 |
| [`MaxBound`](EMFAsymptotics/MaxBound.lean) | 8 | `max ‖Yᵢ‖ = o_p(n^{1/r})` (Hansen Thm 6.15) |
| [`CDF`](EMFAsymptotics/CDF.lean) | 9 | Cdf characterisation of convergence in distribution for real variables, and the direction weak ⇒ cdf for vectors (Hansen Def 6.2; Hayashi p. 90) |
| [`FixedRegressors`](EMFAsymptotics/FixedRegressors.lean) | 12 | Weighted sums of i.i.d. errors, fixed regressors, the time regression (Hayashi App. 2.A, (2.12.9)–(2.12.11)) |
| [`IndependentJoint`](EMFAsymptotics/IndependentJoint.lean) | 15 | Joint convergence in distribution of independent sequences, sums and differences, sums and stacks of independent normals (Hansen Exercises 7.19, 8.18, 9.2) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
