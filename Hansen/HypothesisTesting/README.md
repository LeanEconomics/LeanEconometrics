# Hansen Chapter 9: Hypothesis Testing, in Lean

This is the `Hansen/HypothesisTesting` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 9 of Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), cited by the
manuscript's printed pages (pp. 221–256). Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 9 develops hypothesis testing in the linear projection model: size, power and p-values,
asymptotic t and Wald tests (Theorems 9.1–9.3), criterion-based tests — minimum distance, F and
Hausman statistics (Theorems 9.4–9.7) — the score test in the normal regression model, the
non-invariance of Wald tests of nonlinear hypotheses, confidence intervals by test inversion,
Bonferroni corrections, test consistency (Theorems 9.8–9.9) and asymptotic local power with the
noncentral chi-square (Theorems 9.10–9.11). The asymptotic statements are corollaries of Hansen
Chapter 7's t and Wald limits and Chapter 8's minimum distance algebra, with F1's generalised
inverses, F3's chi-square, noncentral chi-square and quantile theory and F4's convergence tools;
local alternatives are formalised as a sequence of data-generating processes `Y = X'βₙ + e`. New
here are the absence of atoms of `χ²_q(λ)`, needed for the local power of the Wald test, and the
exact power of the one-sided z-test. Theorems 9.4, 9.5 and 9.7 are proved for linear hypotheses
(the nonlinear case needs an expansion that Chapter 8 proves only inside Theorem 8.10). Twelve
printed errors are recorded in [corrections](docs/corrections.md), with Lean counterexamples to
Theorem 9.1 without Assumption 7.4, to the claimed equivalence of `β = 1` and `βˢ = 1` for every
`s`, to the significance claim for Figure 9.2 at `β̂ = 1.6`, to "`J = |T₂|`" and to the reported
`R²` of Exercise 9.20; the Moore–Penrose step of §9.15 is F1's counterexample, and the Hausman
statistic is shown right for every generalised inverse. The library contains **146 theorems**.

* **Size, power and p-values** (§§9.1–9.7): Definitions 9.1–9.2 (`nullSet`, `altSet`), size and
  power (`rejProb`, `basic_power_eq`, `basic_rejProb_antitone`, `basic_randomized_test`), the
  asymptotic size `1 − G(c)` (`basic_asymptotic_size`), critical values
  (`basic_two_sided_cv`, `basic_one_sided_cv`), p-values and their uniform limit
  (`basic_reject_iff_pValue`, `basic_pValue_tendsto_uniform`).
* **t and Wald tests** (§§9.4, 9.9–9.10): Theorem 9.1 corrected and its printed form refuted
  (`theorem_9_1`, `theorem_9_1_printed_false`), one-sided tests (`ttest_one_sided`), Theorems
  9.2–9.3 (`theorem_9_2`, `theorem_9_3`), (9.7) (`eq_9_7`).
* **Criterion-based tests** (§§9.11–9.15): `J ≥ 0`, `J* = W`, `J⁰ = W⁰`, (9.11)–(9.13), `F = J⁰/q`
  (`crit_jStar_eq_wald`, `crit_jZero_eq_waldHom`, `eq_9_11`, `eq_9_12_13`, `theorem_9_6`), the
  Hausman statistic for every generalised inverse (`crit_hausman_eq_wald`), Theorems 9.4–9.7
  (`theorem_9_4`, `theorem_9_5`, `theorem_9_6_asymptotic`, `theorem_9_7`).
* **Score tests** (§9.16): the constrained MLE, gradient and Hessian, `S` as a homoskedastic Wald
  statistic and as a monotone function of `F` (`score_eq`, `score_eq_F`, `score_strictMono`).
* **Nonlinear hypotheses** (§9.17): `W_s` (`nonlin_wald_s`, `nonlin_fig_9_2`), the corrected
  equivalence of `H₀(s)` (`nonlin_pow_eq_one_odd`, `nonlin_pow_eq_one_even`,
  `nonlin_equiv_printed_false`), Figure 9.2 at `β̂ = 1.6` (`nonlin_fig_9_2_printed_false`),
  minimum distance invariance (`nonlin_md_odd`, `nonlin_md_even`), Gregory–Veall
  (`nonlin_gregory_veall`, `nonlin_md_eq_T2_sq`).
* **Test inversion and Bonferroni** (§§9.19–9.20): `inv_coverage`, `inv_coverage_tendsto`,
  `bonf_le_sum`, `bonf_asymptotic`, `bonf_corrected`, `bonf_uniform_lt`.
* **Power and consistency** (§9.21): the exact z-test power (`power_z_test`, `power_z_mono`,
  `power_z_consistent`), Definitions 9.3–9.4 (`ConsistentAgainst`, `TendstoInProbAtTop`),
  Theorems 9.8–9.9 (`theorem_9_8`, `theorem_9_9`).
* **Local power** (§§9.22–9.23): the local data-generating process (`yLocal`, `lp_olsB_shift`,
  `lp_clt`, `lp_delta`, `lp_local_h`), Theorems 9.10–9.11 (`theorem_9_10`, `theorem_9_11`), the
  local power functions (`lp_power_formulas`, `lp_half_power`, `lp_two_sided_mono`), and
  `χ²_q(λ)` has no atoms (`lp_ncChiSq_singleton`).
* **Instances** (non-vacuity): `crit_instance_9_4`, `crit_instance_9_5`, `lp_instance`, with
  Hansen Ch 7's `insth_assumption74` and `insto_homoskedastic`.
* **Exercises** (§9.24): Exercises 9.1, 9.2 (`exercise_9_2_a`, `exercise_9_2_c`, OLS versions
  `exercise_9_2_a_ols`, `exercise_9_2_c_ols`, from F4's `indjoint_sub_gaussian`), 9.3(a),
  9.4(a), 9.5, 9.7 (= 9.22), 9.8, 9.10, 9.14, 9.15, 9.16(a)–(b), 9.17, 9.19, 9.20, 9.21, 9.23, 9.24(a); the others are discussion,
  simulation or empirical, or listed with a reason in the [source map](docs/source-map.md).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| `HANHypothesisTesting/Basic.lean` | 16 | §§9.1–9.7: hypotheses, size, power, asymptotic size, p-values |
| `HANHypothesisTesting/TTests.lean` | 14 | §§9.4, 9.9–9.10: Theorems 9.1–9.3, (9.7), Wald forms |
| `HANHypothesisTesting/Criterion.lean` | 17 | §§9.11–9.15: `J ≥ 0`, `J* = W`, `J⁰ = W⁰`, F, Hausman algebra, Theorem 9.6 |
| `HANHypothesisTesting/CriterionTests.lean` | 15 | Theorems 9.4–9.7 (linear hypotheses), instances |
| `HANHypothesisTesting/Score.lean` | 7 | §9.16: score tests in the normal regression model |
| `HANHypothesisTesting/Nonlinear.lean` | 12 | §9.17: Lafontaine–White and Gregory–Veall |
| `HANHypothesisTesting/Inversion.lean` | 10 | §§9.19–9.20: test inversion, Bonferroni |
| `HANHypothesisTesting/Power.lean` | 11 | §9.21: exact power, Definitions 9.3–9.4, Theorems 9.8–9.9 |
| `HANHypothesisTesting/LocalPower.lean` | 18 | §§9.22–9.23: Theorems 9.10–9.11, `χ²_q(λ)` without atoms |
| `HANHypothesisTesting/Exercises.lean` | 22 | §9.24: the analytic exercises |
| `HANHypothesisTesting/TwoSamples.lean` | 4 | Exercise 9.2: two independent samples, `√n((β̂₂ − β̂₁) − (β₂ − β₁)) →d N(0, V₁ + V₂)`, the Wald test and its `χ²_k` limit |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```

`scripts/verify.py` builds the library, elaborates all sources freshly in one file, and audits that
every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.
