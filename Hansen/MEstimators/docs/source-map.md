# Source map: Hansen Chapter 22

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 22,
M-Estimators, pp. 761–771, with Exercises 22.1–22.4. Lean names are relative to
`Hansen.MEstimators`; modules are in `HANMEstimators/`. Departures and printed errors are in
[corrections](corrections.md).

The general theory of Chapter 22 is proved once in F6 (`Foundations/ExtremumEstimators`,
namespace `Econometrics.ExtremumEstimators`, "F6" below), in Hayashi's ergodic stationary
setting with Hansen's i.i.d. versions derived (proposal decision 1). The Hansen-numbered items
are restated here under Hansen's names as corollaries citing F6. Also reused: Hayashi Chapter 7
(`Hayashi.ExtremumEstimators`: the probit density, score and log-concavity), F3
(`Econometrics.SamplingDistributions`: `normCDF`, `normPDF`, Mills-ratio bounds), F4
(`RandomSample`, `PlimMat`), F5 (`IsStrictlyStationary`, `IsErgodicProc`) and Miao's
`StructuralEstimation` (`gm_popJac`, `gm_covMat`, `gm_jacobian`, `gm_sampleJac`).

## §22.1 Introduction (p. 761) — `Examples`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 761 | m-estimator `θ̂ = argmin_Θ Sₙ(θ)`, `Sₙ = (1/n) Σ ρ(Yᵢ, Xᵢ, θ)` | F6 `IsMEstimatorMin`, `mObjective` (used throughout) |
| p. 761 | ML is the case `ρ = −log f` | `example_ml_identified`, `exercise_22_1_b` |
| p. 761 | the issues of the chapter | not formalised (overview) |

## §22.2 Examples (pp. 761–762) — `Examples`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 761, 1 | OLS `ρ = (Y − X'θ)²`: score, Hessian, sandwich | `example_ols`, `example_ols_V` |
| p. 761, 2 | NLLS `ρ = (Y − m(X, θ))²`: score | `example_nlls` |
| p. 761, 3 | LAD `ρ = \|Y − X'θ\|` | `example_lad` (`\|u\| = 2ρ_{1/2}(u)`) |
| p. 761, 4 | quantile regression `ρ = (Y − X'θ)(τ − 1{Y − X'θ < 0})` | `checkFn`, `example_quantile_max`, `example_quantile_nonneg`, `example_quantile_convex` |
| p. 761, 5 | ML `ρ = −log f(Y \| X, θ)` | `example_ml_identified` (identification by the KL inequality, F6 `eq_7_2_13`) |
| p. 762 | probit `P[Y = 1 \| X] = Φ(X'θ)` | `example_probit_model` (Hayashi `eq_7_1_14`, `prob_condMean`) |
| p. 762 | probit `ρ = −Y log Φ(X'θ) − (1 − Y) log(1 − Φ(X'θ))` is the negative log density | `probitRho`, `example_probit_rho` (Hayashi `eq_7_1_15`) |
| p. 762 (with Ch 25) | probit criterion convex; probit score | `example_probit_convex` (Hayashi `example_7_6`), `example_probit_score` (Hayashi `eq_7_3_21`) |
| p. 762 | GMM, MD are not m-estimators | not formalised (remark) |

## §22.3 Identification and Estimation (p. 762) — `Examples`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 762 | identification as a property of the distribution | not formalised (definition in words) |
| p. 762 | `S(θ) = E[Sₙ(θ)] = E ρ(Y, X, θ)` | `eq_22_S` |
| p. 762 | `θ` identified by `S` iff the minimiser `θ₀` is unique | `IsIdentifiedBy`, `isIdentifiedBy_iff`; instance `isIdentifiedBy_sq` |
| p. 762 | identification examined model by model; numerical minimisation (PSE Ch 12) | not formalised (remarks) |
| p. 762 | probit marriage estimates (CPS) | empirical, not formalised; printed errors checked: `marriageIndex`, `marriage_index_ge`, `marriage_tail`, `marriage_printed_near_one`, `marriage_corrected_index`, `marriage_corrected_lt` (corrections 1) |
| p. 762 | "increasing yet concave function of age" | false beyond age `8200/167 ≈ 49.1`: `marriage_index_strictMonoOn`, `marriage_index_strictAntiOn`, `marriage_prob_strictAntiOn`, `marriage_not_increasing` (corrections 2) |

## §22.4 Consistency (pp. 762–764) — `Consistency`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 763 | WLLN gives `Sₙ(θ) →p S(θ)` pointwise | `eq_22_S`; F4/F5 laws of large numbers (used by F6 `ulln_ae`) |
| p. 763, Figure 22.1(a) | pointwise convergence does not give `θ̂ → θ₀` | `fig1aCenter`, `fig1aS`, `fig_22_1a` |
| p. 763, Definition 22.1 | uniform convergence in probability | F6 `UnifTendstoInProb`; `def_22_1` (= `sup_Θ \|Sₙ − S\| →p 0`, F6 `unif_iff_sup`) |
| p. 763, Figure 22.1(b) | illustration | not formalised (figure) |
| p. 764, Theorem 22.1 | uniform convergence + well-separated minimum ⇒ `θ̂ →p θ₀` | `theorem_22_1` (F6 `theorem_22_1`) |
| p. 764, Theorem 22.1 cond. 2 | `inf_{‖θ−θ₀‖≥ε} S(θ) > S(θ₀)` | F6 `IsWellSeparatedMin`; printed form `theorem_22_1_cond2_iff` (corrections 4) |
| p. 764 | condition 2 excludes `lim S(θⱼ) = S(θ₀)` with `θⱼ ↛ θ₀` | `wellSeparated_iff_seq`; uniqueness alone insufficient: `identified_not_wellSeparated` |

## §22.5 Uniform Law of Large Numbers (pp. 764–765) — `Consistency`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 764, Theorem 22.2 | ULLN (i.i.d., continuity w.p. 1, envelope, compact `Θ`) | `theorem_22_2` (F6 `theorem_22_2`, from `ulln_ae`; corrections 5) |
| p. 764 | proof cited to PSE Theorem 18.2 | proved in F6 (`ulln_ae`, via Miao's `gm_ulln_scalar` and F5's ergodic theorem) |
| p. 764 | Assumption 2 holds if `ρ` continuous or discontinuities have probability zero | covered: Assumption 2 is stated with probability one (`theorem_22_2`) |
| p. 764 | bracketing/covering-number conditions (PSE 18.2) | deferred (proposal decision 6, empirical processes) |
| p. 764 | Assumption 3 strengthens `E\|ρ\| < ∞`; `G` an envelope | `theorem_22_2_envelope` |
| p. 765 | ULLN extends to time series | `theorem_22_2_ergodic` (F6 `ulln_ae`) |
| p. 765 | clustered samples (Hansen–Lee 2019) | not formalised (cited) |
| p. 765, Theorem 22.3 | consistency of m-estimators | `theorem_22_3` (F6 `theorem_22_3`); time series `theorem_22_3_ergodic` (F6 `mest_consistency_min`); instance `theorem_22_3_instance` |

## §22.6 Asymptotic Distribution (pp. 765–766) — `Normality`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 765 | `ψ`, `ψₙ = ∂Sₙ/∂θ = (1/n) Σ ψᵢ`, `ψ(θ) = ∂S/∂θ` | `eq_22_psi_n` |
| p. 765, fn 2 | FOC `0 = ψₙ(θ̂)` at an interior `θ̂` | `eq_22_foc` |
| p. 765, (22.1) | Taylor expansion of the FOC | F6 `prop_7_8_unif`, `an_taylor` (inside `theorem_22_4`); row-wise form `footnote_3` |
| p. 765 | `∂²Sₙ(θ₀)/∂θ∂θ' →p Q` (WLLN) | F6 `an_hessian_unif`, `footnote_11_rows` (inside `theorem_22_4`) |
| p. 766, (22.2) | `√n ψₙ(θ₀) = n^{-1/2} Σ ψᵢ` | `eq_22_2` |
| p. 766, (22.3) | `0 = ψ(θ₀) = E ψ(Y, X, θ₀)` | `eq_22_3` (F6 `eq_22_3`; corrections 6) |
| p. 766 | CLT `n^{-1/2} Σ ψᵢ →d N(0, Ω)`; `√n(θ̂ − θ₀) →d N(0, Q⁻¹ΩQ⁻¹)` | inside `theorem_22_4` (F6 `eq_7_3_12`, Miao `lemma_12_1_1_iid`) |
| p. 766 | `Q(θ) = ∂²S/∂θ∂θ'`, `Q = Q(θ₀)` | `gm_popJac` (Miao) in `theorem_22_4` |
| p. 766, Theorem 22.4 | asymptotic normality | `theorem_22_4` (F6 `theorem_22_4`; Assumption 4 replaced, corrections 6); instance `theorem_22_4_instance` |
| p. 766 | sufficient condition for Assumption 3: continuously differentiable scores | `theorem_22_4` hypotheses; such scores are Lipschitz (Assumption 4): `theorem_22_4_lipschitz` |
| p. 766 | ML: `Q = Ω`, `V = Q⁻¹ = Ω⁻¹` | `theorem_22_4_ml`; information equality `ml_information_equality` (F6 `exercise_7_2_b`); general ML normality F6 `prop_7_9` |
| p. 766 | remarks on Assumptions 1–5 | not formalised (discussion) |

## §22.7 Asymptotic Distribution Under Broader Conditions (p. 767)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 767, Theorem 22.5, (22.4) | `L²`-modulus condition replaces Assumption 4 | deferred (proposal decision 6: stochastic equicontinuity, PSE 18.5, Andrews 1994); symbol clash recorded (corrections 3) |
| p. 767, Theorem 22.6 | Lipschitz, bounded variation, combinations, VC classes | deferred (proposal decision 6: empirical-process theory) |

## §22.8 Covariance Matrix Estimation (p. 768) — `Covariance`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 768 | `Ω̂ = (1/n) Σ ψ̂ᵢψ̂ᵢ'`, `Q̂ = (1/n) Σ ∂²ρᵢ(θ̂)/∂θ∂θ'` | `omegaHat` (`omegaHat_posSemidef`); `Q̂` is Miao's `gm_sampleJac` |
| p. 768, (22.5) | `V̂ = Q̂⁻¹Ω̂Q̂⁻¹` (consistency not stated) | `eq_22_5` (F6 `eq_22_5`; corrections 7) |
| p. 768 | `ρ` not twice differentiable: case by case | not formalised (remark) |
| p. 768 | degree-of-freedom scaling `n/(n − k)` | not formalised (no claim) |
| p. 768 | ML `V̂ = Q̂⁻¹` not robust to misspecification | `eq_22_5_ml_iff` |
| p. 768 | Stata `,r` option | not formalised (software) |
| p. 768 | cluster-robust `Ω̂` | `omegaCluster`, `omegaCluster_posSemidef`, `omegaCluster_id` |
| p. 768 | `Ω̂` unaltered for serially uncorrelated scores; Newey–West `Ω̂` | `omegaNW`, `omegaNW_zero`; HAC consistency: F5 `HACConsistency` (not restated) |
| p. 768 | standard errors `√(diag n⁻¹V̂)` | `stdErr`, `stdErr_sq` |

## §22.9 Technical Proofs (pp. 768–770) — `Consistency`, `Normality`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 768, proof of Theorem 22.1, step 1 | `0 ≤ S(θ̂) − S(θ₀) ≤ 2 sup \|Sₙ − S\| →p 0` | `theorem_22_1_step1` (F6; corrections 8) |
| pp. 768–769, step 2 | `‖θ̂ − θ₀‖ > ε ⇒ S(θ̂) − S(θ₀) ≥ δ` | inside `theorem_22_1` (F6) |
| p. 769, Figure 22.2 | illustration | not formalised (figure) |
| p. 770 | population mean value expansion `0 = ψ(θ̂) + Q(θₙ*)(θ₀ − θ̂)` | `footnote_3` (F6 `eq_7_3_5`) |
| p. 770, fn 3 | intermediate value varies by row | `footnote_3`; single mean value false: `footnote_3_single_false` (F6 `footnote_10`) |
| p. 770 | `Q(θₙ*) →p Q` | F6 `footnote_11_rows` (inside `theorem_22_4`) |
| p. 770 | `vₙ(θ) = √n(ψₙ(θ) − ψ(θ))`, `√n ψ(θ̂) = −vₙ(θ₀) + rₙ` | `theorem_22_4_decomp` |
| p. 770, (22.6) | asymptotic equicontinuity | `IsAsympEquicontinuousAt`; instance `isAsympEquicontinuousAt_location` |
| p. 770 | Assumption 4 ⇒ (22.6) (PSE Theorem 18.5) | deferred (proposal decision 6) |
| p. 770, (22.7) and the bound on `P(‖rₙ‖ > η)` | `rₙ = o_p(1)` | `theorem_22_4_rn` |
| p. 770 | conclusion `√n(θ̂ − θ₀) →d Q⁻¹N(0, Ω)` | `theorem_22_4` (F6, smooth route) |

## §22.10 Exercises (p. 771) — `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 22.1 (a) | conditional density of `Y` given `X = x` is `f(y − x'θ)` | `exercise_22_1_a` (new; F6 corrections 35 left it open) |
| Exercise 22.1 (b) | `ρ = −log f(Y − X'θ)`, `ψ = X f'(e)/f(e)` | `exercise_22_1_b` (F6 `exercise_22_1`) |
| Exercise 22.1 (c) | asymptotic covariance `V = (E[XX'] I_f)⁻¹` | `exercise_22_1_hessian`, `exercise_22_1_info`, `exercise_22_1_expect`, `exercise_22_1_c`; `Ω` factorisation F6 `exercise_22_1_omega` |
| Exercise 22.2 (a) | `ψ = −X g'(e)` | `exercise_22_2_a` (F6) |
| Exercise 22.2 (b) | `V = (E[XX'g''])⁻¹E[XX'g'²](E[XX'g''])⁻¹` | `exercise_22_2_b` (F6), `exercise_22_2_popJac`, `exercise_22_2_covMat` with `theorem_22_4`; implicit centring `exercise_22_2_center` (corrections 9) |
| Exercise 22.3 (a) | sketch; continuity and differentiability of `u⁴/4` | sketch not formalised (figure); `exercise_22_3` (`C^∞`) |
| Exercise 22.3 (b)–(c) | `ψ = −Xe³`, `Q = 3E[XX'e²]`, `Ω = E[XX'e⁶]`, `V` | `exercise_22_3` (F6), `exercise_22_3_V` (`sandwich_smul`); `exercise_22_3_counterexample` (corrections 9) |
| Exercise 22.4 (a) | sketch; smoothness of `1 − cos u` | sketch not formalised (figure); `exercise_22_4` (`C^∞`) |
| Exercise 22.4 (b)–(c) | `ψ = −X sin e`, `Q = E[XX' cos e]`, `Ω = E[XX' sin² e]` | `exercise_22_4` (F6); identification fails: `exercise_22_4_periodic` (corrections 9) |
