# Corrections and departures: F2 Inequalities

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Appendix B,
Useful Inequalities, pp. 979–998. Lean names are relative to `Econometrics.Inequalities`; modules
are in `EMFInequalities/`. Every book item is located in the [source map](source-map.md).

## Printed errors (false or misstated claims)

1. **Proof of (B.40) Bernstein, p. 990.** The book: `exp(−t ε + εt/2) = exp(−εt/2) =
   exp(−ε²/(4σ² + 4Mε/3))` with `t = ε/(2σ² + 2Mε)`. With this `t`, `εt/2 = ε²/(4σ² + 4Mε)`, as
   (B.54) and (B.40) state; the `/3` is spurious. Proved: `bernstein_exponent`, `bernstein_upper`
   ((B.54)), `eq_B_40`. Counterexample to the printed equality (`σ² = M = ε = 1`: `1/8 ≠ 3/16`):
   `bernstein_printed_false`.

2. **Proof of (B.50) Rosenthal, pp. 996–997.** With `Sₙ = ∑ Xᵢ²` the book writes the `c_r` step as
   `|Sₙ|^{r/2−1} = |Xᵢ + ∑_{j≠i} Xⱼ|^{r/2−1} ≤ c(|Xᵢ|^{r/2} + |∑_{j≠i} Xⱼ|^{r/2−1})` and then
   `E[Sₙ|Sₙ|^{r/2−1}] = ∑ E[Xᵢ²|Sₙ|^{r−2}]`. The terms must be squared and the exponent is
   `r/2 − 1`: `|Sₙ|^{r/2−1} = |Xᵢ² + ∑_{j≠i} Xⱼ²|^{r/2−1} ≤ c(|Xᵢ|^{r−2} + |∑_{j≠i} Xⱼ²|^{r/2−1})`
   and `E Sₙ^{r/2} = ∑ E[Xᵢ² Sₙ^{r/2−1}]`; the next line of the book (with `E|Xᵢ|^r`) is consistent
   only with the corrected forms. Proved: (B.80) corrected (`ros_step`), (B.81) (`ros_base`), the
   interpolation `μ₂μ_{r−2} ≤ μ₂^{r/2} + μ_r` (`ros_interp`), (B.82) (`ros_recursion`) and (B.50)
   with the book's `R_r = 2^{r(r−2)/8} M_r` (`eq_B_50`). Counterexamples to both printed identities
   (one summand `X₁ = 2`, `r = 6`): `ros_printed_false`.

3. **Proof of (B.49) Whittle, pp. 995–996.** (a) `E ξᵢ^{2r}` is bounded with Whittle's first
   inequality at exponent `2r`, so the constant there is `C₁,₂ᵣ = M₂ᵣB₂ᵣ`, not `C₁ᵣ`; the stated
   `C₂ᵣ = 4^r K_r C₁ᵣ^{1/2} B₂ᵣ^{1/2}` inherits this. (b) The final display has
   `((tr A′A)^{r/2})^{r/2}`; since `∑ᵢⱼ aⱼᵢ² = tr A′A` the bound is `(tr A′A)^{r/2}`.
   Counterexample to the printed equality: `wq_printed_exponent_false`. (c) The sentence "The first
   inequality is Minkowski's, the second is Cauchy–Schwarz" skips the first (Khintchine) step.
   (d) The identity `(X + Y)′A(X − Y) = X′AX − Y′AY` needs `A` symmetric (the statement allows any
   `A`; `X′AX` depends only on `(A + A′)/2`). (e) "`Xᵢ − Yᵢ = ηᵢεᵢ` with `εᵢ` an independent
   Rademacher variable" requires enlarging the probability space. See departure 5 for the proof
   used here.

4. **(B.37) Markov's inequality (strong form), p. 983.** The display reads
   `P[g(X) > ε] ≤ −1 E[g(X)1{g(X) > ε}]`: the `ε` of `ε⁻¹` is missing. Proved with `ε⁻¹`:
   `eq_B_37`.

5. **(B.27)–(B.28), p. 982.** `g : ℝ^m → ℝ` is applied to a random vector `X ∈ ℝ^k` (and to
   `Y ∈ ℝ^m` with `X ∈ ℝ^k` in (B.28), where `E‖g(Y)‖` should read `E|g(Y)|`). Stated with `g`
   defined on the space where `X` (resp. `Y`) lives, any finite-dimensional real normed space:
   `eq_B_27`, `eq_B_28`. Continuity of `g` is proved from convexity
   (`probability_convex_continuous`), not assumed.

6. **Label, p. 988.** "Proof of Boole's Inequality (B.29)" is the proof of (B.24): `eq_B_24`.

7. **(B.62), p. 991.** The middle expression has a stray `∑_{i=1}^n` (it is a bound for a single
   `i`). Not used here (departure 7).

8. **(B.67)–(B.68), p. 992.** `exp(aᵢεᵢ)` should be `E exp(aᵢεᵢ)`, the numerator
   `exp(−aᵢ) + exp(−aᵢ)` should be `exp(−aᵢ) + exp(aᵢ)`, and the `λ` in `exp(λ²aᵢ²/2)` is
   undefined (it is `1`). Proved as stated without `λ`: `radAvg_exp_le`, `eq_B_43`, with (B.66)
   `eq_B_66`.

9. **Proof of (B.33), p. 988.** The calculation `E[ee′] = E[YY′] − E[YX′](E[XX′])⁻E[XY′]`
   silently uses that the columns of `E[XY′]` lie in the range of `E[XX′]` (needed when
   `E[XX′]` is singular and `(·)⁻` is a generalised inverse). Proved (`mcs_range`) and used for
   every generalised inverse: `eq_B_33`.

10. **(B.52) Billingsley, p. 998.** "Without loss of generality assume `σₙ² = 1`" is impossible when
    `σₙ = 0`; the inequality still holds then (every `Sᵢ = 0` a.s.). Proved for all `σₙ ≥ 0`:
    `eq_B_52`.

11. **Typos** (recorded, no mathematical content): "matices" (proof of (B.17)), "simplies" (proof of
    (B.39)), "Bonferrroni", "Bernsteins's", "defintion" (proof of (B.40)), "Khinchine" (after
    (B.49)), the extra parenthesis in `Γ((r + 1)/2))` ((B.45)), `w₁` for `c` in the proof of
    (B.45), "the the characteristic function" (proof of (B.42)).

## Departures (statements or proofs that differ from the book)

1. **Khintchine constant (B.45), p. 984.** For `r > 2` the book's `K_r = 2^{r/2}Γ((r+1)/2)/π^{1/2}`
   (the Gaussian `E|Z|^r`) comes from a limit argument: the replacement step (B.72)–(B.73) and then
   the central limit theorem with uniform integrability. The inequality is proved here with the
   explicit constant `K_r = 2(r/e)^{r/2}` (`khintchineConst`; `K_r = 1` for `r ≤ 2` as in the book),
   from the exponential inequality (B.43) and `y^r ≤ (r/λ)^r e^{λy−r}` with `λ = √r/(∑aᵢ²)^{1/2}`
   (`rad_rpow_le_exp`, `radAvg_khintchine`, `eq_B_45`). The constant is within a factor `√2` of the
   book's for large `r`; every later use needs only that `K_r` is finite. The Marcinkiewicz–Zygmund,
   Whittle and Rosenthal constants `M_r = 2^r K_r`, `C₁ᵣ = M_r B₁ᵣ`, `R_r = 2^{r(r−2)/8} M_r` use this
   `K_r` (`mzConst`, `rosConst`).

2. **Symmetrisation (B.44) and Marcinkiewicz–Zygmund (B.47).** The book uses an independent copy
   `Y` of `X` and the symmetry of `X − Y`. Here, for every sign vector `s`,
   `E|∑Xᵢ|^r ≤ 2^r E|∑ sᵢXᵢ|^r` is proved on the original space (`symm_sign_bound`) by splitting
   the sum by the signs and perturbing each part by the other (Jensen for an independent mean-zero
   perturbation, `symm_convex_perturb`, which is the book's step (B.63)/(B.69)). (B.44) then needs
   only that the `εᵢ` take values `±1` and are independent of `(X₁, …, Xₙ)` (`eq_B_44`); (B.47)
   averages over `s` and applies Khintchine for fixed coefficients, without Rademacher variables
   (`eq_B_47`). The book's proof of (B.44) treats maxima over `j ≤ J` of `J` sums; the statement
   (B.44) is the case `J = 1`, which is what is proved.

3. **Whittle (B.48).** As in the book, (B.47) for `aᵢXᵢ`; the bound
   `E(∑aᵢ²Xᵢ²)^{r/2} ≤ B₁ᵣ(∑aᵢ²)^{r/2}` is obtained by Jensen with weights `aᵢ²/∑aⱼ²` instead of
   Minkowski's inequality (same constant `C₁ᵣ = M_r B₁ᵣ`): `eq_B_48`.

4. **Bernstein (B.40)–(B.41).** The bound `E exp(tXᵢ) ≤ exp(σᵢ²t²) ≤ exp(σᵢ²εt/(2σ²))` is obtained
   from `e^y ≤ 1 + y + y²` for `|y| ≤ 1` (`bernstein_exp_le`) instead of the power series bounds
   (B.55)–(B.56); `σ²` may be any upper bound for `∑ E Xᵢ²` (resp. `maxⱼ ∑ᵢ E Xⱼᵢ²`), which contains
   the book's equality case (`eq_B_40`, `eq_B_41`).

5. **Whittle for quadratic forms (B.49).** In view of error 3 the book's route is replaced by a
   decoupling argument on the original space: `X′AX − E X′AX = D + O` with
   `D = ∑ Aᵢᵢ(Xᵢ² − E Xᵢ²)` (bounded by (B.48)) and `O = ∑_{i≠j} AᵢⱼXᵢXⱼ = 2 · 2⁻ⁿ ∑_δ O_δ`, where
   `O_δ = ∑_{δᵢ=1,δⱼ=0}(Aᵢⱼ + Aⱼᵢ)XᵢXⱼ` (`wq_decouple`), and for each split `δ` (B.48) is applied
   conditionally on the first block and then to each coefficient (`wq_offdiag`). The theorem holds
   for every real `A` with the explicit `C₂ᵣ = 2^{r−1} 2^r M_r B₂ᵣ (1 + 2^r M_r)`
   (`whittleQuadConst`, `eq_B_49`), which differs from the book's (erroneous) constant.

6. **Rosenthal (B.50).** For `0 < r ≤ 2` the bound holds with constant `1 ≤ R_r` (Lyapunov,
   `rosConst_ge_one`); the hypotheses `E Xᵢ² < ∞` and `E|Xᵢ|^r < ∞` are both assumed (the right
   side is infinite otherwise). The interpolation step is proved as in the book from Hölder's
   inequality for each `i` (B.31), Hölder over `i` (B.11) and the geometric mean inequality (B.4).

7. **von Bahr–Esseen (B.42).** For `1 ≤ r ≤ 2` the book's proof (von Bahr and Esseen, 1965)
   represents `E|X|^r` through the characteristic function ((B.59)–(B.60)). Here the elementary
   inequality `|a + b|^r ≤ |a|^r + rψ(a)b + 2|b|^r` with `ψ(a) = sign(a)|a|^{r−1}`
   (`vbe_core`, `vbe_pointwise`) gives `E|U + Y|^r ≤ E|U|^r + 2E|Y|^r` for `Y` independent of `U`
   with `E Y = 0` (`vbe_step`), and (B.42) follows by induction (`vbe_sum`, `eq_B_42`), with the
   book's constant `2`. The real-variable steps (B.61) and (B.64) are proved (`eq_B_61`, `eq_B_64`);
   (B.59)–(B.60), (B.62)–(B.63) and (B.65) are not formalised (not needed).

8. **Kolmogorov (B.51).** The book defers the proof to *Probability and Statistics for
   Economists*, Theorem 7.13. It is proved directly by first-passage decomposition (no martingale
   theory): `E[Sₙ²1_{A_k}] ≥ E[S_k²1_{A_k}] ≥ ε²P[A_k]` (`maximal_sq_indicator_mono`), `eq_B_51`.

9. **Jensen (B.27)–(B.29), Hölder (B.31), Minkowski (B.34), Lyapunov (B.35).** Stated with the
   finite moments that make the Bochner integrals meaningful (Hansen's "for which `E‖X‖ < ∞`");
   (B.26) is also given for the Lebesgue integral with no integrability assumption
   (`eq_B_26_lintegral`). Random matrices use the Frobenius norm (`fnorm`) of F1.

10. **(B.15).** The book states it for `m × k` and `k × m` matrices; proved for any `m × k` and
    `k × p` (`eq_B_15_frobenius`, `eq_B_15_spectral`). (B.21) is stated for complex eigenpairs
    `(λ, v)` of `AB` (`eq_B_21`), and in real form (`matrices_eigen_real_form`); the book cites
    Zhang and Zhang (2006).

11. **Probability measure and measurability.** Random variables are measurable functions on a
    probability space; independence is Mathlib's `iIndepFun`/`IndepFun`; probabilities are
    `μ.real`. Maxima `max_{1≤j≤n}|·| > c` in (B.51)–(B.52) are written `∃ j ∈ [1, n], |·| > c`.
