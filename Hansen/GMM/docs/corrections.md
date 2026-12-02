# Corrections and departures: Hansen Chapter 13

Bruce E. Hansen, *Econometrics* (2022, manuscript pages), Chapter 13, pp. 414–443. Each item
gives what the book says, what is true, and the Lean names. Formulas were checked on the page
images. Names are relative to `Hansen.GMM` unless qualified.

## Printed errors

1. **Theorem 13.5 (p. 419).** Printed: "The inequality `≥` can be replaced with `>` if
   `W ≠ Ω⁻¹`." False. `V(W) = (Q'WQ)⁻¹Q'WΩWQ(Q'WQ)⁻¹` is invariant to `W ↦ cW`
   (`geff_sandwich_smul`), so `W = 2Ω⁻¹ ≠ Ω⁻¹` gives `V(W) − V(Ω⁻¹) = 0`, which is not positive
   definite, already in an overidentified design (`ℓ = 2`, `k = 1`, `Q = (1, 0)'`, `Ω = I`:
   `theorem_13_5_printed_false`); and in the just-identified case `V(W) = (Q'Ω⁻¹Q)⁻¹` for every
   nonsingular `W` (`geff_just`), e.g. `ℓ = k = 2`, `Q = Ω = I`, `W = diag(1, 2)`
   (`theorem_13_5_printed_false_just`). Corrected statement: `V(W) − V(Ω⁻¹) ≥ 0`, with equality
   iff `Q'W = MQ'Ω⁻¹` for some nonsingular `k × k` matrix `M` (`theorem_13_5_eq_iff`,
   `theorem_13_5_corrected`; Hayashi's footnote 11, `footnote_11_suff`, `footnote_11_nec`);
   otherwise the difference is a nonzero positive semidefinite matrix, which need not be
   positive definite.
2. **§13.6 (p. 417).** Printed: `J(β) = n(Z'Y − Z'Xβ)'W(Z'Y − Z'Xβ)`. With
   `ḡₙ = n⁻¹(Z'Y − Z'Xβ)` and `J = nḡₙ'Wḡₙ` the factor is `n⁻¹` (`glin_jLin_eq`). The minimiser is
   unaffected. (The next display, `0 = ∂J/∂β = 2(∂ḡₙ/∂β)'Wḡₙ`, likewise drops the factor `n`.)
3. **§13.18 (p. 427).** "Minimization of the GMM criterion subject to this restriction has
   solutions as described in (13.15)": the reference should be (13.16) (`exercise_13_6`,
   `grest_mvreg_one_step`); (13.15) is the cluster-robust estimator.

## Departures

1. **Proposition 13.1 (p. 432)** is stated "under general regularity conditions" with the proof
   omitted. The conditions supplied (`prop_13_1`): an i.i.d. sample; a compact parameter set `B`
   containing a ball around `β`; `g(w; ·)` continuous on `B` and measurable in `w`; identification
   (`E g(β') = 0` on `B` only at `β`); an integrable envelope of `sup_B ‖g‖` (Miao's Assumption
   12.1.7); `g(w; ·)` differentiable on the ball with a Jacobian continuous and dominated by an
   integrable function on a smaller closed ball; `E‖g(β)‖² < ∞`; `Q` of full column rank;
   `Ŵ →p W > 0` with `Ŵ` symmetric; `β̂` a measurable maximiser of `−½ḡₙ'Ŵḡₙ` on `B`. Proved via
   F6's `prop_7_7` and `prop_13_1`.
2. **Theorems 13.9–13.10** cite Assumption 8.3; for the linear restriction `R'β = c` the
   hypothesis used is Assumption 8.1 (`rank R = q`, `R'β = c`), which is Assumption 8.3 for a
   linear `r`.
3. **Theorem 13.11**: the estimator is any measurable minimiser of `J` over `r(β) = 0`; the
   weight matrix is assumed positive semidefinite in every sample (Hansen restricts to `W > 0`),
   which makes the criterion decomposition `J(β) = J(β̂) + n(β̂ − β)'Q̂'ŴQ̂(β̂ − β)` usable for
   Chapter 8's `theorem_8_10`.
4. **Theorem 13.12** is proved for linear hypotheses `R'β = c` with the same `Ω̂` in both
   criteria (Hayashi's Proposition 3.8, `prop_3_8_a_linear`), which is what the proof in §13.28
   uses ((13.16)). Nonlinear hypotheses, and a different constrained weight `Ω̃`, are open items.
5. **Theorems 13.16–13.17** state the rank condition "`E[Z₂Y₂']` has full rank `k₂`" (resp.
   `E[Z₂(Y₂', Y₃')]`). The proof, as a subset test (Theorem 13.15), needs `rank E[Z_aX'] = k`,
   which the printed condition does not imply: with `Z₂ = Z₁ + U`, `Y₂ = Z₁` the moment matrix
   `E[Z_aX'] = [[1, 1], [1, 1]]` is singular while `E[Z₂Y₂] = 1` (`gtst_endog_rank_printed`).
   `theorem_13_16` and `theorem_13_17` are stated with `rank E[Z_aX'] = k`.
6. **Weight matrices** are taken in sample-moment scaling (`Ŵ` with `Ŵ →p W`), as Hansen
   remarks on p. 418; the data-form estimator (13.6) equals the moment form for any rescaling
   (`glin_moment_form`, `glin_tsls_scale`).
