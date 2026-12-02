# Corrections and departures: Hansen Chapter 12

Bruce E. Hansen, *Econometrics* (2022, manuscript pages), Chapter 12, pp. 332–413. Each item
gives what the book says, what is true, and the Lean names. Formulas were checked on the page
images. Names are relative to `Hansen.InstrumentalVariables` unless qualified.

## Printed errors

1. **§12.34, proof of (12.68) (p. 384).** Printed: `Y = Y(0) + X(0)C + Z(X(1) − Y(0))C`.
   True: `Y = Y(0) + X(0)C + Z(X(1) − X(0))C` (substitute `X = X(0) + Z(X(1) − X(0))` into
   `Y = Y(0) + XC`; the next display already uses the correct term). Corrected identity:
   `late_identity`; the printed identity is false: `late_identity_printed_false`
   (`Y(0) = 1`, `Y(1) = 3`, `X(0) = 0`, `X(1) = 1`, `Z = 1`: `Y = 3`, printed value `1`).
2. **§12.34, proof of (12.68) (p. 385).** Printed: the last line of the display
   `= E[C | X(1) − X(0) = 1](E[X | X = 1] − E[X | Z = 0])`. True:
   `E[X | Z = 1] − E[X | Z = 0]` (as in the following display). The printed expression is false:
   `E[X | X = 1] = 1`, and in `late_instance` (independent uniform `Z` and type `U`,
   `X(z) = z ∧ U`) `E[X | X = 1] − E[X | Z = 0] = 1` while `P[X(1) − X(0) = 1] = 1/2`
   (`late_step_printed_false`). The corrected statement is `eq_12_68`.
3. **§12.34 (p. 384).** "The independence of `u` and `Z`" should read `U` (Assumption 12.3).
   Notation only; `Assumption123` uses `U`.
4. **§12.13, the LIML first-order condition (p. 349).** The display mixes `Y₂` and `X₂` for the
   endogenous regressors (`Y₂'M₁(Y₁ − Y₂β̂₂) − κ̂X₂'M_Z(Y₁ − Y₂β̂₂)`, and (12.38)
   `Y₂'(M₁ − κ̂M_Z)X₂β̂₂ = X₂'(M₁ − κ̂M_Z)Y₁`). They are the same variable (`X₂ = Y₂`);
   `eq_12_38` is stated with `Y₂` throughout. The derivation also uses, without saying so, that
   the minimiser `γ̂` of (12.34) has a nonzero first coordinate (so that it can be normalised to
   `(1, −β̂₂')'`); `eq_12_38` and `liml_eq_kclass` take a normalised minimiser as hypothesis,
   and `liml_attained` shows that a minimiser exists.
5. **Theorem 12.10 (p. 366).** Printed: under `H₀ : β₂ = 0`, "t-statistics have exact `N(0, 1)`
   distributions". With the homoskedastic standard errors (`s²`), the exact conditional law of a
   `t`-statistic is Student's `t_{n−k}` (Hansen Chapter 5, Theorem 5.8), not `N(0, 1)`; the
   `F` statistic part is correct. Corrected: `theorem_12_10` (`F ~ F_{q,n−k}` and
   `T ~ t_{n−k}`). Also, (12.53) defines `F = W/q` where the text means the homoskedastic
   `W⁰/q`. No Lean counterexample to the printed `N(0, 1)` claim is given (it would need
   `t_m ≠ N(0, 1)` as laws, which the dependencies do not provide).
6. **§12.26 (p. 365).** The display after "In this case (12.50) equals" has `β̂ − β̂` on the left;
   it should be `β̂ − β` (`gen_beta2_zero`).
7. **§12.35–12.38.** In (12.82) and the surrounding text the instrument is written `zᵢ`, `xᵢ` (lower
   case) in the `t`-statistic but `Zᵢ`, `Xᵢ` elsewhere; notation only.

## Departures

1. **Setting of Theorems 12.1–12.6, 12.11, 12.16–12.17 (decision 1).** They are proved as
   corollaries of Hayashi's ergodic-stationary single-equation GMM results (Propositions 3.1–3.4,
   3.7, 3.9), via `asy_gmmAssumptions`, `asy_assumption35`, `asy_assumption36` (i.i.d. data are
   ergodic stationary; `Zᵢeᵢ` i.i.d. with mean zero is an m.d.s.). The 2SLS estimator is
   Hayashi's `tsls` in sample-moment form; its data form `(X'P_ZX)⁻¹X'P_ZY` is `tslsData`,
   linked by `est_tsls_gmm`. Lean's `A⁻¹ = 0` for singular `A` makes the estimators defined in
   every sample.
2. **Theorem 12.3.** The homoskedastic estimator `V̂⁰_β = σ̂²(Q̂_XZQ̂_ZZ⁻¹Q̂_ZX)⁻¹` is shown to
   converge to `(Q_XZQ_ZZ⁻¹Q_ZX)⁻¹E[e²]` without homoskedasticity, as Hansen states; this equals
   `V_β` only under `E[e² | Z] = σ²` (`asy_homoskedastic`).
3. **Theorem 12.4** is stated for any `r` continuous at `β` (Hansen assumes Assumption 7.3,
   which includes differentiability).
4. **Theorem 12.6** is the nonlinear Wald theorem in the form `W = n(θ̂ − θ₀)'(R̂'V̂_βR̂)⁻¹(θ̂ − θ₀)`
   (Hayashi's `waldNLin`), with the size statement through Hansen Chapter 9's
   `ttest_chiSq_tail`, `ttest_chiSq_cv`.
5. **Theorem 12.11** is stated under Assumption 12.2 for `(Y, X, Z)` (which needs `E‖X‖⁴ < ∞`,
   not listed by Hansen, for `Ω̂`) and `E[ZX'] = E[ZZ']A`; with a least squares `Â` the estimator
   is 2SLS (`eq_12_29`) and the theorem follows from Theorems 12.2–12.3 and `gen_vbeta_eq`.
6. **Theorem 12.17.** Proved for `C*` (both Sargan statistics with the full-sample `σ̂²`), as
   Hayashi's `C` statistic with `Ŝ = σ̂²Q̂_ZZ` and `Ŝ₁₁ = F'ŜF`; `C = C* + o_p(1)` and the
   algebraic identity `N = C*` are not formalised (see the source map).
7. **Theorems 12.10 and 12.15** are stated conditionally on `(X, Z)`: the regressors are fixed
   matrices and the error is `N(0, σ²Iₙ)` (Hansen Chapter 5's normal regression model).
8. **Theorem 12.18** is formalised for the IV/2SLS limit with `k = ℓ = 1` and `C = 1`
   (Hayashi's Analytical Exercise 10); identification failure (§12.35) in the same scalar model.
9. **LATE** conditional means are the elementary `E[f | A] = E[f1_A]/P[A]` (`lateCondMean`).
10. **(12.26)** is stated for any solution of the IV normal equations with an intercept, which is
    what the derivation uses.
