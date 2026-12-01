# Source map: F6 ExtremumEstimators

Shared infrastructure for Fumio Hayashi, *Econometrics* (Princeton University Press, 2000) and
Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages). F6 is not
a book chapter: it proves the general extremum-estimator theory that Hayashi Ch 7–8 and Hansen
Ch 13 and 22–27 import. The book-numbered general results carry the books' names here; the
examples and model-specific exercises belong to the chapter projects ("chapter project" below:
Hayashi Ch 7 `Hayashi/ExtremumEstimators`, Hansen Ch 22 `Hansen/MEstimators`, Hansen Ch 13
`Hansen/GMM`, Hansen Ch 24 `Hansen/QuantileRegression`). Pass 1 covers consistency: Hayashi
§§7.1–7.2 (pp. 445–469) with Analytical Exercise 1 (p. 501) and the general Review Questions,
Hansen §§22.1–22.5 (pp. 761–765), the consistency half of Hansen Proposition 13.1 (p. 432) and
the convexity lemma for Hansen Ch 24. Pass 2 covers asymptotic normality and testing: Hayashi
§§7.3–7.4 (pp. 469–497) with Analytical Exercises 2–3 and the general Review Questions of §§7.3–7.4,
Hansen §§22.6–22.8 (pp. 765–768) and Exercises 22.1–22.4 (p. 771), the distribution half of
Hansen Proposition 13.1, and Miao's Theorem 12.1.2. Lean names are relative to
`Econometrics.ExtremumEstimators`; departures are in [corrections](corrections.md).

## Hayashi §7.1 Extremum Estimators (pp. 446–456)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 446, (7.1.1) | `θ̂` maximises `Qₙ(θ)` subject to `θ ∈ Θ ⊆ ℝ^p` | `IsExtremumEstimator` |
| p. 446 | A continuous function on a compact set has a maximum | Mathlib `IsCompact.exists_isMaxOn` (used in `lemma_7_1`) |
| p. 446, Lemma 7.1 | Compact `Θ`, `Qₙ` continuous in `θ`, measurable in the data: a measurable maximiser exists | `lemma_7_1`, `lemma_7_1_min`; selection `margGood`, `margNext`, `margIdx`, `marg_exists`, `marg_measurableSet`, `marg_measurable_idx`, `marg_invariant` |
| p. 447 | Compactness is something we wish to avoid (CES bounds) | Not formalised (remark); Prop 7.2 below |
| p. 447, (7.1.2) | M-estimator objective `Qₙ(θ) = (1/n) Σ m(w_t; θ)` | `mObjective`, `mObjective_eq_sampleMean`, `mObjective_neg` |
| p. 447, (7.1.3) | GMM objective `−½ gₙ'Ŵgₙ`; maximising it minimises `gₙ'Ŵgₙ` | `gmmObjective`, `gmmObjective_isMaxOn_iff` (Miao's `gm_sampleMoment`, `gm_quadForm`) |
| pp. 447–448 | Classical minimum distance: `gₙ` not a sample mean; the consistency theorem covers it | `prop_7_1`, `theorem_22_1_max` (abstract `Qₙ`) |
| p. 448, (7.1.4)–(7.1.5) | Likelihood of an i.i.d. sample; maximising the likelihood is maximising the log likelihood | `eq_7_1_5` (with Miao's `ml_likelihood`, `ml_isMaxOn_likelihood_iff`) |
| p. 448, fn 1 | Notation `θ₀` for the true value | Not formalised (notation) |
| p. 448, fn 2 | `f = 0` cannot be logged | Positivity assumed (corrections 15) |
| p. 449, (7.1.6) | ML is an M-estimator with `m = log f` | `eq_7_1_6` |
| p. 449, remarks | Serial correlation; ML vs GMM with `E(w_t − μ(θ₀)) = 0` (7.1.7); efficiency of ML (Amemiya's counterexample) | Not formalised (remarks; GMM efficiency: `eq_7_3_36`; ML vs GMM bound (7.3.37) cited, corrections 33) |
| pp. 449–450, Example 7.1 | Normal mean: ML = GMM = sample mean | Chapter project (Hayashi Ch 7) |
| p. 450, (7.1.8)–(7.1.11) | Joint density `f(y\|x;θ)f(x;ψ)`; with `θ`, `ψ` unrelated, conditional ML = joint ML | `condML_eq_jointML` |
| p. 451 | Conditional ML less efficient when `θ`, `ψ` related (Gouriéroux–Monfort) | Not formalised (cited to Gouriéroux–Monfort) |
| p. 451, Example 7.2, (7.1.12)–(7.1.13) | Normal linear regression, ML = OLS | Chapter project (Hayashi Ch 7; Hayashi Ch 1) |
| pp. 451–452, Example 7.3, (7.1.14)–(7.1.15) | Probit likelihood | Chapter project (Hayashi Ch 7/8) |
| p. 452, (7.1.16)–(7.1.17) | Reparameterisation; an extremum estimator is invariant iff `Q̃ₙ(λ) = Qₙ(τ⁻¹(λ))` | `eq_7_1_17` |
| p. 453 | ML (joint or conditional) is invariant | `ml_invariant` (cf. Miao `ml_invariance`, `ml_invariance_profile`) |
| p. 453, (7.1.18)–(7.1.19) | NLS: `m(w_t; θ) = −(y_t − φ(x_t; θ))²` | `mObjective` with that `m`; identification below |
| p. 453, Example 7.4 | CES production function | Chapter project / not formalised (model) |
| p. 454, (7.1.20)–(7.1.24) | Linear and nonlinear GMM, generalised nonlinear IV | `gmmObjective` (general `g`); linear specifics: chapter project |
| pp. 454–455, Example 7.5, (7.1.25)–(7.1.27) | Euler-equation moment conditions | Chapter project (cf. Miao `example_12_1_1`) |
| p. 455, RQ 7.1.1–7.1.2 | Probit by NLS and by GMM | Chapter project |
| p. 455, RQ 7.1.3 | ML not available for the GMM model | Not formalised (no claim) |
| pp. 455–456, RQ 7.1.4 | `E(ε\|x) = 0 ⇒ E(ε h(x)) = 0`; quadratic NLS | Chapter project |
| p. 456, RQ 7.1.5 | GMM is not invariant (`λ = 1/θ`) | Chapter project |

## Hayashi §7.2 Consistency (pp. 456–469)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 456–457, (7.2.1) | Uniform convergence in probability `sup_Θ \|Qₙ − Q₀\| →p 0` | `UnifTendstoInProb`, `unif_iff_sup`, `unif_of_subset_measurable` |
| p. 457, (7.2.2), fn 4 | Vector/matrix random functions: elementwise ⇔ in the norm | `unif_vec_iff` (sup norm) |
| p. 457, Proposition 7.1 | Compact `Θ`, continuity, measurability, identification, uniform convergence ⇒ `θ̂ →p θ₀` | `prop_7_1`, `prop_7_1_min`, `theorem_22_1_max`, `wellSeparatedMax_of_compact`, `unif_continuousOn_limit`, `cons_eventually` |
| p. 458, Proposition 7.2 | Concave `Qₙ`, `θ₀` interior to convex `Θ`, pointwise convergence ⇒ `θ̂` exists w.p.a.1 and `θ̂ →p θ₀` | `prop_7_2`, `prop_7_2_min`, `ccons_det`, `ccons_core` |
| p. 458 | Pointwise convergence of concave functions implies uniform convergence | `convexity_lemma`, `convexity_lemma_convex`, `cvx_limit_concaveOn`, `cvx_unif_of_finite`, `cvx_exists_good`, `cvxVertex`, `cvx_dist_vertex_le`, `cvx_exists_vertex_le`, `cvx_reflect_le` |
| p. 458, fn 5 | Concave functions are continuous (on the interior) | Mathlib `ConcaveOn.continuousOn_interior` (used) |
| p. 458, (7.2.3) | Ergodic theorem: `Qₙ(θ) →p E m(w_t; θ)` | `mest_pointwise` (F5 `ergthm_comp`) |
| p. 459, Lemma 7.2 | ULLN for ergodic stationary data; `E m` continuous | `lemma_7_2`, `ulln_ae` (a.s. and in probability, continuity a.s.) |
| p. 459 | `sup_Θ \|m\|` as dominating function | `mest_envelope_of_sup` |
| p. 459 | Vector ULLN with `E sup ‖h‖ < ∞` | `lemma_7_2_vec` |
| pp. 459–460, Proposition 7.3 | M-estimators, compact `Θ` | `prop_7_3`, `mest_continuousOn`, `mest_measurable` |
| p. 460, fn 6 | Sum of concave functions is concave | `mest_concaveOn` |
| p. 460, Proposition 7.4 | M-estimators, concave `m` | `prop_7_4` |
| pp. 460–461, Example 7.6 | `log Φ` strictly concave (`φ/Φ` decreasing) | Chapter project (needs F3's Mills-ratio bounds) |
| p. 461, (7.2.4)–(7.2.6) | Concavity after reparameterisation; `plim θ̂ = τ⁻¹(plim λ̂)` | `eq_7_2_6`, `prop_7_4_reparam` (corrections 9) |
| p. 461, fn 7 | Necessary condition for concavity: `∂²h/∂x_j² ≥ 0` (printed) | Corrected `footnote_7`; counterexample `footnote_7_printed_false` (corrections 1) |
| pp. 461–462, Example 7.7, (7.2.7) | Normal regression log likelihood concave in `(δ, γ)` | Chapter project |
| p. 462, (7.2.8) | `E(y − h(x))² = E(y − E(y\|x))² + E(E(y\|x) − h(x))²` | `eq_7_2_8` |
| p. 462 | Conditional expectation is the essentially unique minimiser | `eq_7_2_9` (second part) |
| p. 463, (7.2.9) | Strict inequality if `φ(x;θ) ≠ φ(x;θ₀)` w.p.p., equality otherwise | `eq_7_2_9` |
| p. 463, (7.2.10) | Conditional mean identification ⇒ NLS identification | `eq_7_2_10` |
| p. 463, (7.2.11), fn 8 | `E log f(y\|x;θ)` under the true joint density | `IsCondDensity`, `kl_lintegral_ratio` |
| p. 463, (7.2.12) | Kullback–Leibler information inequality | `eq_7_2_12`, `kl_integral_log_le` |
| p. 463, (7.2.13) | Conditional density identification ⇒ identification | `eq_7_2_13` |
| p. 464, Proposition 7.5 | Conditional ML, compact `Θ` | `prop_7_5`; instance `mlb_prop_7_5` (with `mlbDensity`, `mlbLaw`, `mlbθ₀`, `mlb_isProbabilityMeasure`, `mlb_density`, `mlb_law`, `mlb_ne`) |
| p. 464, Proposition 7.6 | Conditional ML, concave log likelihood | `prop_7_6`; instance `mlb_prop_7_6` |
| p. 465, remark 1 | KL inequality for unconditional densities | `kl_unconditional` |
| p. 465, remark 2 | Consistency holds for ergodic stationary (not i.i.d.) data: QML | `prop_7_5`, `prop_7_6` (ergodic stationary hypotheses) |
| pp. 465–466, Example 7.8 | Identification in the normal linear regression model | Chapter project |
| pp. 466–467, Example 7.9, (7.2.14), fn 9 | Probit identification and dominance; `\|log Φ(v)\| ≤ \|log Φ(0)\| + \|v\| + v²` | Chapter project (needs F3) |
| p. 467, (7.2.15) | `Q₀(θ) = −½ E g' W E g`; nonpositive, maximised at `θ₀` | `gmm_core` |
| p. 467 | Uniform convergence of `gₙ` gives that of `Qₙ` (Newey–McFadden p. 2132) | `gmm_unif` |
| pp. 467–468, Proposition 7.7 | Consistency of GMM with compact `Θ` | `prop_7_7`, `prop_7_7_exists`; instance `gmm_instance` (`gmmCoin`, `mlb_integral`); Miao's Theorem 12.1.1 as an instance: `miao_theorem_12_1_1` |
| p. 468 | Concave `Qₙ`: compactness etc. replaced by finiteness of `E g` | Not stated as a proposition by Hayashi; it is `prop_7_2` applied to concave `Qₙ` with pointwise limits from `mest_pointwise` |
| p. 468, RQ 7.2.1 | Necessity of density identification | `review_7_2_1` (corrections 2) |
| p. 468, RQ 7.2.2 | Conditional mean identification necessary and sufficient | `review_7_2_2` |
| p. 468, RQ 7.2.3 | Linear NLS identified iff `E(xx')` nonsingular | Chapter project |
| p. 469, RQ 7.2.4 | Probit NLS identification | Chapter project |
| p. 469, RQ 7.2.5 | QML consistent for the pseudo-true `θ*` | `review_7_2_5` |
| p. 469, RQ 7.2.6 | Linear GMM rank condition ⇔ Prop 7.7(a) | Chapter project (Hayashi Ch 3/7) |
| p. 469, RQ 7.2.7 | Linear GMM objective concave (Hessian `−S'ŴS`) | Chapter project |
| p. 469, RQ 7.2.8 | Identification with singular `W`: `W E g(θ) ≠ 0` | `review_7_2_8`, `review_7_2_8_consistency` |

## Hayashi Problem Set (p. 501)

| Source | Claim | Lean |
| --- | --- | --- |
| Analytical Exercise 1(a) | `a(w) ≠ 1` with positive probability | `exercise_7_1_a` |
| Analytical Exercise 1(b) | Strict Jensen: `E log a < log E a` | `exercise_7_1_b` |
| Analytical Exercise 1(c) | `E a(w) = 1` | `exercise_7_1_c` |
| Analytical Exercise 1(d) | The KL inequality | `eq_7_2_12` |
| Analytical Exercise 2 (a), pp. 502 | `∫ f(y\|x;θ)dy = 1` differentiated under the integral: `∫ s f dy = 0`, `E[s(w;θ₀)\|x] = 0` | `exercise_7_2_a`, `exercise_7_2_deriv`, `cml_integrable_of_density` (interchange proved under integrable bounds; corrections 24) |
| Analytical Exercise 2 (b), pp. 502–503 | Information matrix equality; `∂[s f]/∂θ' = H f + ss' f` | `exercise_7_2_b`, `exercise_7_2_hessian` (per conditioning value; LTE step not formalised, corrections 24) |
| Analytical Exercise 3 (a), (c), (d) | ML = OLS / restricted LS; consistency of `Σ̂`, `Σ̃`; W, LM, LR in matrix form | Chapter project (Hayashi Ch 7; restricted-LS algebra of Hayashi Ch 1, corrections 34) |
| Analytical Exercise 3 (b), p. 503 | `Qₙ(θ̂) = −½log(2π) − ½ − ½log(SSR_U/n)` | `exercise_7_3_b` |
| Analytical Exercise 3 (e), p. 504 | `W = n(SSR_R − SSR_U)/SSR_U`, `LM = n(SSR_R − SSR_U)/SSR_R`, `LR = n log(SSR_R/SSR_U)` | LR form: `exercise_7_3_e_LR`; W and LM forms from the SSR identities of Hayashi Ch 1: chapter project (corrections 34) |
| Analytical Exercise 3 (f), p. 504 | `W ≥ LR ≥ LM` | `exercise_7_3_f` |

## Hansen Chapter 22 M-Estimators (pp. 761–771), §§22.1–22.5

| Source | Claim | Lean |
| --- | --- | --- |
| p. 761, §22.1 | `θ̂ = argmin_Θ Sₙ(θ)`, `Sₙ = (1/n) Σ ρ` | `IsMEstimatorMin`, `mObjective`, `isMEstimatorMin_iff`, `ext_isMinOn_iff_neg` |
| pp. 761–762, §22.2 | Examples (OLS, NLLS, LAD, quantile, ML, probit) | Chapter projects (Hansen Ch 22–25) |
| p. 762, §22.3 | Identification as unique population minimiser; probit marriage example | Definition: hypotheses of `theorem_22_3`; example: chapter project, not formalised (empirical; corrections 4) |
| p. 763, Definition 22.1 | Uniform convergence in probability | `UnifTendstoInProb` |
| p. 764, Theorem 22.1 | Uniform convergence + well-separated minimum ⇒ `θ̂ →p θ₀` | `theorem_22_1`, `IsWellSeparatedMin`, `wellSeparatedMin_iff`; maximisation `theorem_22_1_max` |
| p. 768, proof of Theorem 22.1 | `0 ≤ S(θ̂) − S(θ₀) ≤ 2 sup \|Sₙ − S\|`, so `S(θ̂) →p S(θ₀)` | `theorem_22_1_step1` |
| p. 764, Theorem 22.2 | ULLN for i.i.d. data, continuity w.p. 1, envelope, compact `Θ` | `theorem_22_2` (from `ulln_ae`; corrections 11) |
| p. 765 | ULLN extends to time series | `ulln_ae`, `mest_consistency_min` |
| p. 765, Theorem 22.3 | Consistency of m-estimators | `theorem_22_3` (from `mest_consistency_min`); continuity of `S` and well-separation derived (`wellSeparatedMin_of_compact`) |
| p. 765, §22.6, (22.1)–(22.2) | First-order condition `0 = ψₙ(θ̂)`, Taylor expansion, `√n ψₙ(θ₀) = n^{-1/2} Σ ψᵢ` | `eq_7_3_4` (orientation via `isMEstimatorMin_iff`), `eq_7_3_5`, `an_taylor` |
| p. 766, (22.3) | Population first-order condition `E ψ(θ₀) = 0` | `eq_22_3` (interchange under an integrable bound; corrections 27) |
| p. 766, Theorem 22.4 | `√n(θ̂ − θ₀) →d N(0, Q⁻¹ΩQ⁻¹)` | `theorem_22_4` (i.i.d.; Lipschitz Assumption 4 replaced by a continuously differentiable, dominated score, corrections 27); general form `prop_7_8`, `prop_7_8_unif` |
| p. 766 | ML: `Q = Ω`, `V = Q⁻¹` | `prop_7_9`, `eq_7_3_13` |
| pp. 769–770, proof of Theorem 22.4 | Population mean value expansion and stochastic equicontinuity (PSE Thm 18.5) | Deferred (proposal decision 6, the empirical-process step); the smooth route is `theorem_22_4` |
| p. 767, Theorems 22.5–22.6 | Stochastic-equicontinuity conditions | Deferred (proposal decision 6); notation slip recorded (corrections 5) |
| pp. 767–768, §22.8, (22.5) | `V̂ = Q̂⁻¹Ω̂Q̂⁻¹` | `eq_22_5` (consistency under uniform convergence near `θ₀`, corrections 28) |
| p. 768, §22.8 | Cluster and Newey–West versions of `Ω̂` | Not formalised (estimators defined, no claim; HAC consistency is F5's `HACConsistency`) |
| p. 771, Exercise 22.1 (a) | Conditional density `f(y − x'θ)` | Not formalised (translation of a density; corrections 35) |
| p. 771, Exercise 22.1 (b)–(c) | `ρ = −log f(e)`, `ψ = X f'(e)/f(e)`, `V = (E[XX'] I_f)⁻¹` | `exercise_22_1`, `exercise_22_1_omega` (with `prop_7_9`/`theorem_22_4`) |
| p. 771, Exercise 22.2 (a) | `ψ = −X g'(e)` | `exercise_22_2_a`, `hansenLin`, `hansenLin_apply`, `hansen_hasFDerivAt_resid` |
| p. 771, Exercise 22.2 (b) | `V = (E[XX'g''])⁻¹E[XX'g'²](E[XX'g''])⁻¹` | `exercise_22_2_b` with `theorem_22_4`; implicit `E[Xg'(e)] = 0`: `exercise_22_2_center` (corrections 20) |
| p. 771, Exercise 22.3 | `g = u⁴/4`: smoothness, `ψ = −Xe³`, `Q = 3E[XX'e²]`, `Ω = E[XX'e⁶]` | `exercise_22_3`; counterexample to the implicit centring `exercise_22_3_counterexample` (corrections 20); sketch (a): not formalised (figure) |
| p. 771, Exercise 22.4 | `g = 1 − cos u`: `ψ = −X sin e`, `Q = E[XX'cos e]`, `Ω = E[XX'sin²e]` | `exercise_22_4`, `exercise_22_4_periodic` (identification fails); sketch: not formalised (figure) |

## Hansen Chapter 13 (§13.25) and Chapter 24

| Source | Claim | Lean |
| --- | --- | --- |
| p. 432, §13.25 | Nonlinear GMM criterion `J(β) = n gₙ'Ŵgₙ` | `hansenJ`, `hansenJ_isMinOn_iff` |
| p. 432, Proposition 13.1 | Distribution of nonlinear GMM "under general regularity conditions" | Consistency half: `prop_13_1_consistency` (corrections 14); distribution half: `prop_13_1` (i.i.d., conditions of `prop_7_10`) |
| Ch 24, §24.7 (route) | Consistency of LAD / quantile regression by convexity | `convexity_lemma_convex`, `prop_7_2_min`; Theorems 24.3–24.4 themselves: chapter project |

## Miao Chapter 12 (DynamicProgramming `StructuralEstimation`)

| Source | Claim | Lean |
| --- | --- | --- |
| Miao p. 389, Theorem 12.1.1 | Consistency of GMM | `miao_theorem_12_1_1` (instance of `prop_7_7`) |
| Miao pp. 388–390 | ULLN `gm_ulln_scalar` | used by `ulln_ae` |
| Miao p. 389 | `gm_quadForm_perturb`, `gm_quadForm_pos`, `gm_continuous_quadForm` | used by `gmm_unif`, `prop_7_7` |

## Hayashi §7.3 Asymptotic Normality (pp. 469–487)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 470, (7.3.1)–(7.3.3) | `Qₙ`, score `s(w;θ)`, Hessian `H(w;θ)` for observation `t` | `mObjective`; `s = Dm(w;θ)eᵢ`, `H = gm_jacobian (D2 w θ)` (hypotheses of `prop_7_8`) |
| p. 470, (7.3.4) | First-order conditions at an interior `θ̂` | `eq_7_3_4` |
| pp. 470–471, Mean Value Theorem | One mean value `x̄` for vector `h` | False as displayed: `footnote_10` (F4 `lemma_2_5_mvt_false`); correct row-wise form `eq_7_3_5`, `mvJac`, `mv_dist_le` (corrections 18) |
| p. 471, fn 10 | Mean value differs by element | `eq_7_3_5` (via Miao `eq_12_3`) |
| p. 471, (7.3.5)–(7.3.7) | Mean value expansion of the sampling error | `prop_7_8_unif` (proof), `an_taylor` |
| p. 471, (7.3.8) | `(1/n)ΣH(w_t;θ̄) →p E H(w_t;θ₀)` | `footnote_11_rows`, `mv_consistent` |
| p. 472, fn 11 | Amemiya Thm 4.1.5: uniform convergence near `θ₀` + consistency ⇒ `hₙ(θ̃) →p h₀(θ₀)` | `footnote_11`, `footnote_11_mat`, `footnote_11_rows` |
| p. 472, fn 12 | Euclidean norm of a matrix | Element-by-element (`PlimMat`, F4) |
| p. 472 | Uniform convergence from the local dominance condition | `an_hessian_unif` (Lemma 7.2 on a closed ball), `an_unif_mono` |
| p. 472, (7.3.9)–(7.3.10) | Slutsky: `√n(θ̂ − θ₀) →d N(0, Ψ⁻¹ΣΨ⁻¹)` | `prop_7_8_unif`, `an_limit`, `an_law`, `prop_7_8_symm` |
| pp. 472–473, Proposition 7.8 | Asymptotic normality of M-estimators | `prop_7_8` (dominance form), `prop_7_8_unif` ((7.3.8) form); corrections 21–22 |
| p. 473, remarks | `θ̂` interior and `(1/n)ΣH(θ̄)` nonsingular w.p.a.1 (Newey–McFadden p. 2152) | Proved: `an_taylor`, `an_det_eq_zero`, `an_tendstoInMeasure_of_eq` (corrections 21) |
| p. 473, remarks | `Σ` the long-run variance; Gordin's condition sufficient | CLT is hypothesis (3); i.i.d. case `eq_7_3_12`; Gordin: F5 (`Gordin`, `MDSCLT`) |
| p. 474, (7.3.11) | Consistent sandwich estimator | `eq_7_3_11` |
| p. 474, (7.3.12) | Lindeberg–Lévy CLT for the score | `eq_7_3_12` (Miao `lemma_12_1_1_iid`) |
| p. 474, (7.3.13) | `Avar = −E[H]⁻¹ = E[ss']⁻¹` | `eq_7_3_13`, `cml_inv_neg`, `cml_covMat_transpose` |
| p. 475, Proposition 7.9 | Asymptotic normality of conditional ML (i.i.d.) | `prop_7_9` (corrections 23) |
| p. 475, remarks | Condition (3) from an interchange condition; unconditional ML | `exercise_7_2_a`, `exercise_7_2_b`; unconditional: `prop_7_9` with `m = log f(w;θ)` |
| p. 475, (7.3.14) | First estimator of `Avar(θ̂)` | `eq_7_3_14` |
| p. 476, (7.3.15) | Second estimator of `Avar(θ̂)` | `eq_7_3_15` (under uniform convergence, corrections 25) |
| p. 476 | Finite-sample comparison of the estimators (Davidson–MacKinnon) | Not formalised (remark) |
| pp. 476–477, Example 7.10, (7.3.16)–(7.3.19) | Normal linear regression | Chapter project (Hayashi Ch 7) |
| pp. 477–478, Example 7.11, (7.3.20)–(7.3.26) | Probit | Chapter project (Hayashi Ch 7); printed "between 0 and 2" checked (corrections 19) |
| p. 478, (7.3.27) | GMM objective `−½gₙ'Ŵgₙ` | `gmmObjective` |
| p. 479, (7.3.28)–(7.3.29) | GMM first-order condition | `eq_7_3_28` (Miao `eq_12_2`) |
| p. 479, (7.3.30)–(7.3.33) | Mean value expansion of `gₙ` | `eq_7_3_5` (row-wise), `prop_7_10_unif` (proof) |
| p. 480, Proposition 7.10 (a) | Asymptotic normality of GMM | `prop_7_10`, `prop_7_10_unif` (corrections 26, 38) |
| p. 480, Proposition 7.10 (b), (7.3.34) | Consistent `Avar` estimator | `eq_7_3_34` |
| pp. 480–481 | Linear GMM as a special case (Proposition 3.1) | Chapter project (Hayashi Ch 3) |
| p. 481, (7.3.36) | Efficient GMM, bound `(G'S⁻¹G)⁻¹` | `eq_7_3_36` (Miao `gm_efficiency`, `gm_efficient_var`) |
| p. 481 | `J → χ²(K − p)` (cited, Newey–McFadden §9.5) | Not formalised in F6 (corrections 33) |
| p. 481 | Estimation of `S` (VARHAC, i.i.d. sample second moment) | F5 (`VARHAC`, `HACConsistency`); not restated |
| pp. 481–482, (7.3.37) | GMM `Avar ≥ E[ss']⁻¹` (cited, Newey–McFadden Thm 5.1) | Not formalised in F6 (corrections 33) |
| p. 482, (7.3.38)–(7.3.39) | Score as moment function: GMM = ML | `review_7_3_4` (the variance); numerical equality is the definition (`K = p`, likelihood equations) |
| pp. 483–484, (7.3.40)–(7.3.44) | Common Taylor format for M-estimators | `prop_7_8_unif` (first conclusion), `an_taylor` |
| p. 484, (7.3.45)–(7.3.48) | GMM in the common format, `Ψ = −G'WG` | `review_7_3_5` |
| p. 485, Table 7.1 | Summary of the substitutions | `prop_7_8_unif`, `review_7_3_5` |
| p. 486, (7.3.49) | `Σ = −Ψ` for ML and efficient GMM | ML: hypothesis (3) of `prop_7_9` (`exercise_7_2_b`); GMM: `eq_7_3_49` |
| p. 486, RQ 7.3.1 | `E sₙ(θ₀) = 0`, `−E Hₙ = n E[sₙsₙ']` | Not formalised (i.i.d. rescaling of Proposition 7.9's (3); chapter project) |
| p. 486, RQ 7.3.2–7.3.3 | Linear regression model | Chapter project |
| pp. 486–487, RQ 7.3.4 | Score-GMM attains the inverse information | `review_7_3_4` |
| p. 487, RQ 7.3.5 | GMM Taylor expansion steps (a)–(d) | `review_7_3_5` |
| p. 487, RQ 7.3.6 | Why the GMM distance is halved | `review_7_3_6` |

## Hayashi §7.4 Hypothesis Testing (pp. 487–497)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 488, (7.4.1)–(7.4.3) | Null `a(θ₀) = 0`, `A₀` of full row rank | Hypotheses `hnull`, `hrank` (`Function.Injective A₀'`) |
| p. 488, (7.4.4) | Constrained estimator; consistent (cited) | `eq_7_4_4` |
| p. 488, fn 18 | Asymptotic normality of `θ̃` (cited) | `prop_7_11_a` (corrections 29) |
| p. 489, (7.4.5), (A)–(D) | Working assumptions | (A): `prop_7_8_unif`/`review_7_3_5`; (B): CLT hypothesis; (C): `prop_7_11_a`; (D): hypothesis `Ψ(θ₀) = −Σ` |
| p. 489, (7.4.6)–(7.4.7) | Mean value and Taylor expansion of `√n a(θ̂)` | `eq_7_4_7`, `trin_jac_plim` |
| p. 490, (7.4.8) | `√n a(θ̂) = −A₀Ψ⁻¹√n ∂Qₙ(θ₀)/∂θ + o_p` | `eq_7_4_11` (proof), `trin_isop_mulVecE`, `trin_isop_near`, `trin_mul_near` |
| p. 490, (7.4.9) | `Avar(a(θ̂)) = A₀Ψ⁻¹ΣΨ⁻¹A₀' = A₀Σ⁻¹A₀'` | `eq_7_4_9`, `trin_V` |
| p. 490, (7.4.10) | The quadratic form is `χ²(r)` | `trin_chisq`, `trinQ`, `trin_qstar` (F3 `gq_mahalanobis`) |
| pp. 490–491, (7.4.11)–(7.4.14) | Wald statistic `→d χ²(r)` (Lemma 2.4(d)) | `eq_7_4_11`, `trin_quad`, `trin_inner_smul`, `trin_limit` |
| p. 491, (7.4.15) | Lagrange first-order conditions | `eq_7_4_15`, `trin_det_mul_transpose` |
| pp. 491–492, (7.4.16)–(7.4.20) | Taylor expansions of the constrained problem; the bordered system | `prop_7_11_a`, `trin_border_eq`, `trin_plim_fromBlocks` |
| p. 492, (7.4.21)–(7.4.22) | Partitioned-inverse solution | `trin_bordered` (with Mathlib `det_fromBlocks₁₁`), `trin_proj1`, `trin_proj2` |
| p. 492, (7.4.23)–(7.4.24) | `Avar(√nγₙ) = (A₀Σ⁻¹A₀')⁻¹`; χ² | `prop_7_11_a`, `trin_T_alg`, `trin_qstar` |
| pp. 492–493, (7.4.25)–(7.4.26) | LM statistic (score form) | `eq_7_4_25`, `trin_inner_mat`, `trin_trinQ_eq` |
| p. 493, (7.4.27) | `LR = n(θ̂ − θ̃)'(−Ψ)(θ̂ − θ̃) + o_p` | `eq_7_4_30` (proof), `trin_taylor2`, `trin_consistent_between` |
| p. 493, (7.4.28)–(7.4.30) | LR `→d χ²(r)` under (D) | `eq_7_4_30`, `trin_limit` |
| p. 494 | Numerical differences are `o_p` | `prop_7_11` (each statistic is `q*(dₙ) + o_p`) |
| p. 494, Proposition 7.11 | The trinity | (a) `prop_7_11_a`, `eq_7_4_4`; (b), (c) `prop_7_11` for ML/M-estimators; efficient GMM: Wald via `eq_7_4_11` (corrections 30–31) |
| p. 495, Table 7.2 | Wald, LM, LR for ML and efficient GMM | `prop_7_11` (ML), `eq_7_4_11` (Wald for GMM) |
| p. 496, RQ 7.4.1 | LM for ML in OPG form | Not formalised (a choice of `Σ̃`, (7.4.13); covered by `eq_7_4_25` with any consistent `Σ̃`) |
| p. 496, RQ 7.4.2 | Derive (7.4.18) | ML: `prop_7_11_a` (proof); GMM part: not formalised (corrections 31) |
| p. 496, RQ 7.4.3 | LR needs `Σ = −Ψ` | Not formalised (explanation; the role of (D) is visible in `eq_7_4_30`) |
| p. 496, RQ 7.4.4 | Serial correlation breaks all three | Not formalised (no hypothesis-level claim beyond (B) failing) |
| p. 496, RQ 7.4.5 | Robust LM without (D) | Not formalised in F6 (chapter project) |
| pp. 496–497, RQ 7.4.6 | Second-order mean value expansion; (7.4.27) for M-estimators | `trin_taylor2`, `eq_7_4_30` (corrections 32) |
| p. 497, RQ 7.4.7 | (7.4.27) for GMM | Not formalised (corrections 31) |

## Hayashi §7.5 Numerical Optimization (pp. 497–500)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 497–500, (7.5.1)–(7.5.9), RQs 7.5.1–7.5.2 | Newton–Raphson, Gauss–Newton | Chapter project (Hayashi Ch 7; algorithms, not in the F6 brief) |

## Miao Chapter 12, Theorem 12.1.2

| Source | Claim | Lean |
| --- | --- | --- |
| Miao p. 391, Theorem 12.1.2 | Asymptotic normality of GMM | Generalised by `prop_7_10`, `prop_7_10_unif` (corrections 38) |
| Miao p. 390, (12.3) | Row-wise mean value theorem | used by `eq_7_3_5` |

## Non-vacuity instances (pass 2)

One concrete model per theorem family discharges every hypothesis and concludes the theorem
(module `Instances`): i.i.d. fair coin tosses (`instP`, `instW`, pass 1's `mlbLaw`), `θ₀ = 1/2`,
`Θ = [0, 1]` (`instΘ`); the M/quasi-ML model `m = −2(y − θ)²` (`instM`, `instDm`, `instD2`;
`Σ = −Ψ = 4`, `instS`); the restriction `a(θ) = θ − 1/2` (`instA`, `instDa`); GMM for the mean
(`gmmCoin`, `instDg`, `Ŵ = 1`).

| Theorem | Instance | Supporting lemmas |
| --- | --- | --- |
| `prop_7_8` | `prop_7_8_instance` | `inst_mest`, `inst_clt`, `inst_jac`, `inst_det`, `inst_jac_continuous` |
| `prop_7_9` | `prop_7_9_instance` | `inst_popJac`, `inst_covMat`, `inst_mean`, `inst_L2` |
| `theorem_22_4` | `theorem_22_4_instance` | `inst_jac_neg`, `inst_popJac_neg`, `inst_norm_Dm`, `inst_popM` |
| `prop_7_10` | `prop_7_10_instance` | `inst_gmm_cons`, `inst_gmm_pop`, `inst_gmm_L2`, `inst_gmm_popJac`, `inst_jac_g` |
| `prop_7_11_a` | `prop_7_11_a_instance` | `inst_θt`, `inst_hu`, `inst_rank`, `inst_hasStrictFDerivAt_a`, `inst_jac_a`, `inst_const_cons` |
| `prop_7_11` (b), (c) | `prop_7_11_instance` | as above |

Model facts: `inst_isProbabilityMeasure`, `inst_randomSample`, `inst_integral`, `inst_θ₀_mem`,
`inst_mem`, `inst_ball_sub`, `inst_ball_sub'`, `inst_y`, `inst_θ_eq`, `inst_bound`,
`inst_hasStrictFDerivAt_m`, `inst_hasFDerivAt_s`, `inst_score`, `inst_S_posDef`. These also
instantiate the engine and the lemmas used inside the proofs (`prop_7_8_unif`, `eq_7_4_11`,
`eq_7_4_25`, `eq_7_4_30` via `prop_7_11`).
