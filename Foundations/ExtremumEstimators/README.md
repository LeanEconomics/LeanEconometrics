# F6 Extremum Estimators, in Lean

This is the `Foundations/ExtremumEstimators` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It is the
shared extremum-estimator layer for the formalisations of Fumio Hayashi, *Econometrics*
(Princeton University Press, 2000) and Bruce E. Hansen, *Econometrics* (Princeton University
Press, 2022; cited by the manuscript's pages). Run the commands below from this directory.
[Return to the library index](../../README.md).

Both passes are done. Pass 1 (consistency) covers Hayashi's §§7.1–7.2 (Extremum Estimators and
Consistency, pp. 445–469) with Analytical Exercise 1 and the general Review Questions 7.2.1,
7.2.2, 7.2.5 and 7.2.8, Hansen's §§22.1–22.5 (Definition 22.1, Theorems 22.1–22.3, pp. 761–765),
the consistency half of Hansen's Proposition 13.1 (p. 432) and the convexity-lemma route of
Hansen's Chapter 24. Pass 2 (asymptotic normality and testing) covers Hayashi's §§7.3–7.4
(pp. 469–497: Propositions 7.8–7.11, Tables 7.1–7.2, Analytical Exercises 2 and 3(b), (e), (f),
Review Questions 7.3.4–7.3.6 and 7.4.6), Hansen's §§22.6–22.8 (Theorem 22.4, (22.3), (22.5)) and
Exercises 22.1–22.4, the distribution half of Hansen's Proposition 13.1, and generalises Miao's
Theorem 12.1.2. The general theorems carry the books' numbers; the chapter projects
(Hayashi Ch 7, Hansen Ch 13 and 22–27) add the examples and the model-specific exercises.
Every theorem is proved in Hayashi's ergodic stationary setting and Hansen's i.i.d. versions are
derived from it (an i.i.d. sample is ergodic stationary, F5's `erg_randomSample`). Proved here
although the books cite them: Lemma 7.1 (a measurable maximiser exists, by a
Kuratowski–Ryll-Nardzewski-type selection), Proposition 7.1, Proposition 7.2 with the convexity
lemma, Lemma 7.2 (the uniform law of large numbers), the Kullback–Leibler information
inequality, Amemiya's plim lemma (footnote 11), the "technicalities" of p. 473 (interiority and
invertibility hold only with probability approaching one), the information matrix equality
under an explicit interchange condition, the consistency and asymptotic normality of the
constrained estimator (7.4.4) with its Lagrange multipliers, and the second-order mean value
expansion of Review Question 7.4.6. The vector mean value theorem displayed on pp. 470–471 is
false (footnote 10 says so); every expansion is done row by row. Uniform convergence in
probability, consistency and `o_p` statements use Mathlib's outer measure, so no measurability
of suprema, mean values or estimators is needed there; measurability is assumed only where a
convergence in distribution is concluded. The common engine of §§7.3–7.4 is `an_taylor`: if
`AₙUₙ = −Bₙcₙ` with probability approaching one, `Aₙ →p A` (nonsingular), `Bₙ →p B` and
`cₙ →d Z`, then `Uₙ = −A⁻¹Bcₙ + o_p`; it gives Propositions 7.8 and 7.10 and, on `ℝ^{p+r}` with the
bordered matrix of (7.4.20), the constrained estimator. The Wald, LM and LR statistics are each
shown to equal the common quadratic form `q*(dₙ) = (A₀Σ⁻¹dₙ)'(A₀Σ⁻¹A₀')⁻¹(A₀Σ⁻¹dₙ)` up to `o_p`,
whose limit is `χ²(r)` (F3's `gq_mahalanobis`). Hansen's Theorem 22.4 is proved with a
continuously differentiable score in place of its Lipschitz condition (whose proof needs the
deferred stochastic equicontinuity of PSE Theorem 18.5). Footnote 7 (p. 461) has the sign of a
second-derivative condition wrong and is corrected with a Lean counterexample; all departures are
recorded in [corrections](docs/corrections.md), and the [source map](docs/source-map.md) lists
every item. Non-vacuity: i.i.d. fair coin tosses satisfy all hypotheses of Propositions 7.5, 7.6
(Bernoulli ML) and 7.7 (GMM for the mean), and, with the quasi-likelihood `m = −2(y − θ)²`
(`Σ = −Ψ = 4`), the restriction `θ = 1/2` and GMM for the mean, of Propositions 7.8–7.11 and
Hansen's Theorem 22.4 (`prop_7_8_instance`, `prop_7_9_instance`, `theorem_22_4_instance`,
`prop_7_10_instance`, `prop_7_11_a_instance`, `prop_7_11_instance`).
The library contains **232 theorems**.

* **Extremum estimators** (Hayashi §7.1; Hansen §22.1): `IsExtremumEstimator` (7.1.1),
  `IsMEstimatorMin` and the two orientations (`isMEstimatorMin_iff`), the M-estimator objective
  `mObjective` (7.1.2), the GMM objective `gmmObjective` (7.1.3) and Hansen's `hansenJ`
  (`gmmObjective_isMaxOn_iff`, `hansenJ_isMinOn_iff`), ML (`eq_7_1_5`, `eq_7_1_6`), conditional
  ML (`condML_eq_jointML`), invariance (`eq_7_1_17`, `ml_invariant`).
* **Measurable maximisers** (Hayashi Lemma 7.1): `lemma_7_1`, `lemma_7_1_min`, with the selection
  `margIdx` and `marg_measurableSet`, `marg_measurable_idx`, `marg_invariant`.
* **Uniform convergence and consistency** (Hayashi (7.2.1)–(7.2.2), Prop 7.1; Hansen Def 22.1,
  Thm 22.1): `UnifTendstoInProb`, `unif_iff_sup`, `unif_vec_iff`, `unif_continuousOn_limit`,
  `IsWellSeparatedMax`, `IsWellSeparatedMin`, `wellSeparatedMax_of_compact`,
  `theorem_22_1_step1`, `theorem_22_1`, `theorem_22_1_max`, `cons_eventually`, `prop_7_1`,
  `prop_7_1_min`.
* **The convexity lemma** (Hayashi p. 458; Newey–McFadden Thm 2.7; Hansen Ch 24):
  `convexity_lemma`, `convexity_lemma_convex`, `cvx_limit_concaveOn`, the cube bound
  `cvx_exists_vertex_le`, `cvx_reflect_le`.
* **Consistency without compactness** (Hayashi Prop 7.2, (7.2.5)–(7.2.6), fn 7): `prop_7_2`,
  `prop_7_2_min`, `ccons_det`, `ccons_core`, `eq_7_2_6`, `footnote_7`,
  `footnote_7_printed_false`.
* **Uniform laws of large numbers** (Hayashi Lemma 7.2; Hansen Thm 22.2): `ulln_ae`, `lemma_7_2`,
  `lemma_7_2_vec`, `theorem_22_2`.
* **M-estimators** (Hayashi Props 7.3–7.4; Hansen Thm 22.3): `prop_7_3`, `prop_7_4`,
  `prop_7_4_reparam`, `mest_pointwise` (7.2.3), `mest_concaveOn` (fn 6), `mest_envelope_of_sup`,
  `mest_consistency_min`, `theorem_22_3`.
* **Identification** (Hayashi (7.2.8)–(7.2.13), Analytical Exercise 1, RQs 7.2.1–7.2.2):
  `eq_7_2_8`, `eq_7_2_9`, `eq_7_2_10`, `review_7_2_2`, `IsCondDensity`, `kl_integral_log_le`,
  `exercise_7_1_a`, `exercise_7_1_b`, `exercise_7_1_c`, `eq_7_2_12` (the Kullback–Leibler
  inequality), `eq_7_2_13`, `review_7_2_1`, `kl_unconditional`.
* **Conditional ML** (Hayashi Props 7.5–7.6, RQ 7.2.5): `prop_7_5`, `prop_7_6`, `review_7_2_5`;
  Bernoulli instances `mlb_prop_7_5`, `mlb_prop_7_6`.
* **GMM** (Hayashi Prop 7.7, (7.2.15), RQ 7.2.8; Hansen Prop 13.1; Miao Thm 12.1.1): `gmm_unif`,
  `gmm_core`, `prop_7_7`, `prop_7_7_exists`, `review_7_2_8`, `review_7_2_8_consistency`,
  `prop_13_1_consistency`, `miao_theorem_12_1_1`, `gmm_instance`.

* **Mean value expansions** (Hayashi pp. 470–472, fns 10–11): `eq_7_3_4`, `footnote_10`,
  `mvJac`, `eq_7_3_5`, `mv_dist_le`, `mv_consistent`, `footnote_11`, `footnote_11_mat`,
  `footnote_11_rows`.
* **Asymptotic normality of M-estimators** (Hayashi Prop 7.8, (7.3.10)–(7.3.11), Table 7.1):
  the engine `an_taylor`, `an_limit`, `an_law`; `prop_7_8_unif`, `prop_7_8`, `prop_7_8_symm`,
  `an_hessian_unif`, `eq_7_3_11`.
* **Conditional ML and Hansen's Theorem 22.4** (Hayashi Prop 7.9, (7.3.12)–(7.3.15), Analytical
  Exercise 2; Hansen (22.3)–(22.5)): `eq_7_3_12`, `eq_7_3_13`, `prop_7_9`, `eq_7_3_14`,
  `eq_7_3_15`, `exercise_7_2_deriv`, `exercise_7_2_a`, `exercise_7_2_hessian`, `exercise_7_2_b`,
  `eq_22_3`, `theorem_22_4`, `eq_22_5`.
* **Asymptotic normality of GMM** (Hayashi Prop 7.10, (7.3.28), (7.3.34)–(7.3.36), (7.3.49), RQs
  7.3.4–7.3.6; Hansen Prop 13.1; Miao Thm 12.1.2): `eq_7_3_28`, `prop_7_10_unif`, `prop_7_10`,
  `eq_7_3_34`, `eq_7_3_36`, `eq_7_3_49`, `review_7_3_4`, `review_7_3_5`, `review_7_3_6`,
  `prop_13_1`.
* **The Wald statistic and the `o_p` calculus** (Hayashi (7.4.6)–(7.4.11)): `trin_isop_mulVecE`,
  `trin_isop_near`, `trin_mul_near`, `trin_quad`, `trin_chisq`, `trinQ`, `trin_qstar`,
  `trin_limit`, `eq_7_4_7`, `eq_7_4_9`, `eq_7_4_11`.
* **The constrained estimator, LM, LR and the trinity** (Hayashi (7.4.4), (7.4.15)–(7.4.30),
  Prop 7.11, RQ 7.4.6): `eq_7_4_4`, `eq_7_4_15`, `trin_taylor2`, `trin_bordered`,
  `prop_7_11_a`, `eq_7_4_25`, `eq_7_4_30`, `prop_7_11`.
* **Exercises** (Hansen Exercises 22.1–22.4; Hayashi Analytical Exercise 3): `exercise_22_1`,
  `exercise_22_1_omega`, `exercise_22_2_a`, `exercise_22_2_b`, `exercise_22_2_center`,
  `exercise_22_3`, `exercise_22_3_counterexample`, `exercise_22_4`, `exercise_22_4_periodic`,
  `exercise_7_3_b`, `exercise_7_3_e_LR`, `exercise_7_3_f`.

All names are in the namespace `Econometrics.ExtremumEstimators`. The project depends on
`EMFAsymptotics` (F4), `EMFErgodicStationary` (F5), `EMFSamplingDistributions` (F3, the χ² law of
Gaussian quadratic forms) and DynamicProgramming's `StructuralEstimation` (Miao Ch 12).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basic](EMFExtremumEstimators/Basic.lean) | 11 | Extremum estimators, M-estimators, GMM, ML, conditional ML, invariance (Hayashi §7.1, pp. 446–453; Hansen §22.1, §13.25) |
| [MeasurableArgmax](EMFExtremumEstimators/MeasurableArgmax.lean) | 6 | Lemma 7.1: a measurable maximiser exists (Hayashi pp. 446–447) |
| [Consistency](EMFExtremumEstimators/Consistency.lean) | 13 | Uniform convergence in probability, well-separated extrema, Hansen Thm 22.1, Hayashi Prop 7.1 (Hayashi pp. 456–457; Hansen pp. 762–768) |
| [ConvexityLemma](EMFExtremumEstimators/ConvexityLemma.lean) | 8 | The convexity lemma: pointwise convergence of concave random functions is uniform on compacts (Hayashi p. 458) |
| [ConcaveConsistency](EMFExtremumEstimators/ConcaveConsistency.lean) | 7 | Prop 7.2, (7.2.5)–(7.2.6), footnote 7 (Hayashi pp. 458, 461) |
| [ULLN](EMFExtremumEstimators/ULLN.lean) | 4 | Lemma 7.2 and its vector version, Hansen Thm 22.2 (Hayashi p. 459; Hansen p. 764) |
| [MEstimators](EMFExtremumEstimators/MEstimators.lean) | 10 | Props 7.3–7.4, reparameterisation, Hansen Thm 22.3 (Hayashi pp. 458–461; Hansen p. 765) |
| [Identification](EMFExtremumEstimators/Identification.lean) | 13 | NLS identification (7.2.8)–(7.2.10), the Kullback–Leibler inequality (7.2.11)–(7.2.13), Analytical Exercise 1, RQs 7.2.1–7.2.2 (Hayashi pp. 462–465, 468, 501) |
| [MaximumLikelihood](EMFExtremumEstimators/MaximumLikelihood.lean) | 9 | Props 7.5–7.6, RQ 7.2.5, Bernoulli instances (Hayashi pp. 464–465, 469) |
| [GMM](EMFExtremumEstimators/GMM.lean) | 10 | Prop 7.7, (7.2.15), RQ 7.2.8, Hansen Prop 13.1 (consistency), Miao Thm 12.1.1, GMM instance (Hayashi pp. 467–469; Hansen p. 432) |
| [MeanValue](EMFExtremumEstimators/MeanValue.lean) | 8 | First-order conditions (7.3.4), the row-wise mean value theorem (7.3.5), footnotes 10–11 (Hayashi pp. 470–472) |
| [AsymptoticNormality](EMFExtremumEstimators/AsymptoticNormality.lean) | 17 | The Taylor-expansion engine (7.3.43), Prop 7.8, (7.3.10)–(7.3.11) (Hayashi pp. 470–474, 483–484) |
| [ConditionalML](EMFExtremumEstimators/ConditionalML.lean) | 15 | (7.3.12)–(7.3.15), Prop 7.9, Analytical Exercise 2, Hansen (22.3), Thm 22.4, (22.5) (Hayashi pp. 474–476, 502–503; Hansen pp. 765–768) |
| [GMMNormality](EMFExtremumEstimators/GMMNormality.lean) | 10 | (7.3.28), Prop 7.10, (7.3.34)–(7.3.36), (7.3.49), RQs 7.3.4–7.3.6, Hansen Prop 13.1 (Hayashi pp. 478–487; Hansen p. 432) |
| [Trinity](EMFExtremumEstimators/Trinity.lean) | 16 | `o_p` calculus, the χ² limit, (7.4.6)–(7.4.11), the Wald statistic (Hayashi pp. 487–491) |
| [Constrained](EMFExtremumEstimators/Constrained.lean) | 17 | (7.4.4), (7.4.15)–(7.4.30), Prop 7.11, RQ 7.4.6 (Hayashi pp. 488–497) |
| [Instances](EMFExtremumEstimators/Instances.lean) | 44 | Non-vacuity of Props 7.8–7.11 and Hansen Thm 22.4: the fair-coin quasi-ML, restricted and GMM models |
| [Exercises](EMFExtremumEstimators/Exercises.lean) | 14 | Hansen Exercises 22.1–22.4, Hayashi Analytical Exercise 3 (b), (e), (f) (Hansen p. 771; Hayashi pp. 503–504) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
