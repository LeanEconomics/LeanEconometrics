/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANBinaryChoice.Models
import Mathlib.Analysis.Convex.Deriv
import EMFSamplingDistributions.MillsRatio
import HAYExtremumEstimators.Probit

/-!
# The binary choice likelihood (Hansen, §25.5, pp. 816–817)

The conditional mass function of an index model, the log likelihood, its score and Hessian,
the logit and probit derivatives of `log G`, log-concavity, global concavity and uniqueness of
the maximum likelihood estimator.

* `zOf` (Hansen's `Z = X` if `Y = 1`, `Z = −X` if `Y = 0`), `linkDensity` (`π(Y | X)`),
  `logLik` (`ℓₙ(β) = Σ log G(Zᵢ'β)`); `eq_25_5`: `π(Y | X) = G(X'β)^Y(1 − G(X'β))^(1−Y)
  = G(X'β)^Y G(−X'β)^(1−Y) = G(Z'β)` for symmetric `G`; `lik_logit_density`,
  `lik_probit_density`: Hayashi's logit and probit densities are `linkDensity` with `Λ` and `Φ`.
* `lik_logit_h` (Exercise 25.5): `Λ' = Λ(1 − Λ)`, `h_logit = (log Λ)' = 1 − Λ`,
  `H_logit = −(log Λ)'' = Λ(1 − Λ) ∈ (0, 1/4]`; `lik_probit_h` (Exercise 25.6):
  `h_probit = (log Φ)' = λ = φ/Φ`, `H_probit = λ(x + λ) ∈ (0, 1)` (F3).
* `lik_logconcave_cdf` (p. 816): a positive differentiable log-concave density has a log-concave
  distribution function; `lik_normal_logconcave` (footnote 4) and the instance
  `lik_probit_logconcave` (`Φ` is log-concave); `lik_footnote_4` and the printed error
  `lik_footnote_4_printed_false` (`log φ(x) = −½ log(2π) − x²/2`, not `−log(2π) − x²/2`).
* `eq_25_6`, `eq_25_7`: the score `Sₙ(β) = Σ Zᵢh(Zᵢ'β)` and Hessian
  `Hₙ(β) = Σ XᵢXᵢ'H(Zᵢ'β)` (as Fréchet derivatives, `ZᵢZᵢ' = XᵢXᵢ'`); `lik_hessian_quad`:
  `δ'Hₙ(β)δ = Σ H(Zᵢ'β)(Xᵢ'δ)² ≥ 0`, positive when `H > 0` and the `Xᵢ` span.
* `lik_logG_concave`, `lik_logG_strictConcave`: `H ≥ 0` (`H > 0`) makes `log G` (strictly)
  concave; `lik_logLik_concave`: `ℓₙ` is then globally concave; `lik_mle_unique`: with `log G`
  strictly concave and regressors spanning `ℝᵏ`, the MLE is unique; `lik_logit_concave`,
  `lik_probit_concave`, `lik_logit_unique`, `lik_probit_unique`.
-/

namespace Hansen.BinaryChoice

open MeasureTheory Filter Topology Set
open Econometrics.SamplingDistributions Hayashi.MaximumLikelihoodExamples
open Hayashi.ExtremumEstimators

/-! ### (25.5): the conditional mass function -/

/-- Hansen, (25.5), p. 816: `Z = X` if `Y = 1` and `Z = −X` if `Y = 0`, for an observation
`w = (Y, X)` with `Y` a `Bool`. -/
def zOf {k : ℕ} (w : Bool × (Fin k → ℝ)) : Fin k → ℝ := if w.1 then w.2 else -w.2

/-- Hansen, §25.5, p. 816: the conditional mass function `π(Y | X)` of the index model
`P[Y = 1 | X] = G(X'β)`. -/
noncomputable def linkDensity {k : ℕ} (G : ℝ → ℝ) (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) : ℝ :=
  if w.1 then G (w.2 ⬝ᵥ β) else 1 - G (w.2 ⬝ᵥ β)

/-- Hansen, §25.5, p. 816: the log likelihood `ℓₙ(β) = Σᵢ log G(Zᵢ'β)` of a sample
`(Yᵢ, Xᵢ)`, `i < n`. -/
noncomputable def logLik {n k : ℕ} (G : ℝ → ℝ) (ws : Fin n → Bool × (Fin k → ℝ))
    (β : Fin k → ℝ) : ℝ :=
  ∑ i, Real.log (G (zOf (ws i) ⬝ᵥ β))

/-- `Z'β = ±X'β`. -/
theorem lik_zOf_dot {k : ℕ} (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    zOf w ⬝ᵥ β = if w.1 then w.2 ⬝ᵥ β else -(w.2 ⬝ᵥ β) := by
  unfold zOf
  split_ifs <;> simp

/-- `ZZ' = XX'`: `ZᵢZⱼ = XᵢXⱼ`. -/
theorem lik_zOf_mul {k : ℕ} (w : Bool × (Fin k → ℝ)) (i j : Fin k) :
    zOf w i * zOf w j = w.2 i * w.2 j := by
  unfold zOf
  split_ifs <;> simp

/-- `(Z'δ)² = (X'δ)²`. -/
theorem lik_zOf_sq {k : ℕ} (w : Bool × (Fin k → ℝ)) (δ : Fin k → ℝ) :
    (zOf w ⬝ᵥ δ) ^ 2 = (w.2 ⬝ᵥ δ) ^ 2 := by
  rw [lik_zOf_dot]
  split_ifs <;> simp

/-- **Hansen, (25.5)**, p. 816 (Exercise 25.4): for a link `G` symmetric about zero,
`π(Y | X) = G(X'β)^Y(1 − G(X'β))^(1−Y) = G(X'β)^Y G(−X'β)^(1−Y) = G(Z'β)`. -/
theorem eq_25_5 {k : ℕ} {G : ℝ → ℝ} (hsym : ∀ u, G (-u) = 1 - G u) (y : Bool)
    (x β : Fin k → ℝ) :
    linkDensity G (y, x) β = G (x ⬝ᵥ β) ^ y.toNat * (1 - G (x ⬝ᵥ β)) ^ (1 - y.toNat) ∧
      G (x ⬝ᵥ β) ^ y.toNat * (1 - G (x ⬝ᵥ β)) ^ (1 - y.toNat) =
        G (x ⬝ᵥ β) ^ y.toNat * G (-(x ⬝ᵥ β)) ^ (1 - y.toNat) ∧
      G (x ⬝ᵥ β) ^ y.toNat * G (-(x ⬝ᵥ β)) ^ (1 - y.toNat) = G (zOf (y, x) ⬝ᵥ β) := by
  refine ⟨?_, by rw [hsym], ?_⟩
  · cases y <;> simp [linkDensity]
  · cases y <;> simp [zOf]

/-- The log likelihood is the sum of the log conditional masses, `ℓₙ(β) = Σ log π(Yᵢ | Xᵢ)`. -/
theorem lik_logLik_eq {n k : ℕ} {G : ℝ → ℝ} (hsym : ∀ u, G (-u) = 1 - G u)
    (ws : Fin n → Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    logLik G ws β = ∑ i, Real.log (linkDensity G (ws i) β) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h1, h2, h3⟩ := eq_25_5 hsym (ws i).1 (ws i).2 β
  rw [← h3, ← h2, ← h1]

/-- Hansen, §25.5, p. 816: Hayashi's logit density (`HAYMaximumLikelihoodExamples`) is the
index-model mass function with `G = Λ`. -/
theorem lik_logit_density {k : ℕ} (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    logitDensity w β = linkDensity Real.sigmoid w β := rfl

/-- Hansen, §25.5, p. 816: Hayashi's probit density (`HAYExtremumEstimators`) is the
index-model mass function with `G = Φ`. -/
theorem lik_probit_density {k : ℕ} (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    probDensity w β = linkDensity normCDF w β := rfl

/-- The logit log density is `log Λ(Z'β)`. -/
theorem lik_logitM_eq {k : ℕ} (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    logitM w β = Real.log (Real.sigmoid (zOf w ⬝ᵥ β)) := by
  rw [logitM, lik_logit_density, ← (eq_25_5 Real.sigmoid_neg w.1 w.2 β).2.2,
    ← (eq_25_5 Real.sigmoid_neg w.1 w.2 β).2.1, ← (eq_25_5 Real.sigmoid_neg w.1 w.2 β).1]

/-- The probit log density is `log Φ(Z'β)`. -/
theorem lik_probitM_eq {k : ℕ} (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    Real.log (probDensity w β) = Real.log (normCDF (zOf w ⬝ᵥ β)) := by
  rw [lik_probit_density, ← (eq_25_5 ncdf_neg w.1 w.2 β).2.2,
    ← (eq_25_5 ncdf_neg w.1 w.2 β).2.1, ← (eq_25_5 ncdf_neg w.1 w.2 β).1]

/-! ### `h` and `H` for the logit and probit links -/

/-- Hansen, §25.5, p. 816: `h_logit(x) = 1 − Λ(x)`. -/
noncomputable def hLogit (x : ℝ) : ℝ := 1 - Real.sigmoid x

/-- Hansen, §25.5, p. 816: `H_logit(x) = Λ(x)(1 − Λ(x))`. -/
noncomputable def HLogit (x : ℝ) : ℝ := Real.sigmoid x * (1 - Real.sigmoid x)

/-- Hansen, §25.5, p. 816: `H_probit(x) = λ(x)(x + λ(x))`. -/
noncomputable def HProbit (x : ℝ) : ℝ := millsLower x * (x + millsLower x)

/-- **Hansen, Exercise 25.5**, p. 827: (a) `Λ' = Λ(1 − Λ)`; (b) `h_logit = (log Λ)' = 1 − Λ`;
(c) `H_logit = −(log Λ)'' = Λ(1 − Λ)`; (d) `|H_logit| ≤ 1`, indeed `0 < H_logit ≤ 1/4`. -/
theorem lik_logit_h (x : ℝ) :
    HasDerivAt Real.sigmoid (Real.sigmoid x * (1 - Real.sigmoid x)) x ∧
      HasDerivAt (fun s => Real.log (Real.sigmoid s)) (hLogit x) x ∧
      HasDerivAt hLogit (-HLogit x) x ∧
      0 < HLogit x ∧ HLogit x ≤ 1 / 4 ∧ |HLogit x| ≤ 1 := by
  have hd := Real.hasDerivAt_sigmoid x
  have hp := Real.sigmoid_pos x
  have h1 := Real.sigmoid_lt_one x
  have hpos : 0 < HLogit x := mul_pos hp (by linarith)
  have hq : HLogit x ≤ 1 / 4 := by
    unfold HLogit
    nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)]
  refine ⟨hd, ?_, ?_, hpos, hq, by rw [abs_of_pos hpos]; linarith⟩
  · have h := hd.log hp.ne'
    convert h using 1
    unfold hLogit
    field_simp
  · exact hd.const_sub 1

/-- **Hansen, Exercise 25.6**, p. 827: (a) `h_probit = (log Φ)' = λ = φ/Φ`; (b)
`H_probit = −(log Φ)'' = λ(x + λ)`, which lies in `(0, 1)` (F3 `mills_hasDerivAt_logCdf`,
`mills_hasDerivAt_lower`, `mills_lower_factor`; the bound is P&S Theorem 5.7.7, cited by Hansen
on p. 826). -/
theorem lik_probit_h (x : ℝ) :
    HasDerivAt (fun s => Real.log (normCDF s)) (millsLower x) x ∧
      millsLower x = normPDF x / normCDF x ∧
      HasDerivAt millsLower (-HProbit x) x ∧ 0 < HProbit x ∧ HProbit x < 1 :=
  ⟨mills_hasDerivAt_logCdf x, rfl, mills_hasDerivAt_lower x, (mills_lower_factor x).1,
    (mills_lower_factor x).2⟩

/-! ### Log-concave densities have log-concave distribution functions -/

/-- **Hansen, §25.5**, p. 816: "if a density `f(x)` is log concave then the distribution function
`F(x)` is log concave". Proved for a positive differentiable density `f = F'` with
`F > 0` and `F(x) → 0` as `x → −∞`: log-concavity makes `f'/f` decreasing, so
`k(t) = f(t) − (f'(x)/f(x))F(t)` is increasing on `(−∞, x]` and `k(t) ≥ −(f'(x)/f(x))F(t) → 0`,
giving `f'F ≤ f²`; hence `(log F)' = f/F` is decreasing. -/
theorem lik_logconcave_cdf {f F : ℝ → ℝ} (hfpos : ∀ x, 0 < f x) (hfd : Differentiable ℝ f)
    (hlc : ConcaveOn ℝ univ fun x => Real.log (f x)) (hF : ∀ x, HasDerivAt F (f x) x)
    (hFpos : ∀ x, 0 < F x) (hF0 : Tendsto F atBot (𝓝 0)) :
    ConcaveOn ℝ univ fun x => Real.log (F x) := by
  have hlogd : ∀ x, HasDerivAt (fun s => Real.log (f s)) (deriv f x / f x) x := fun x =>
    (hfd x).hasDerivAt.log (hfpos x).ne'
  have hanti : AntitoneOn (deriv fun s => Real.log (f s)) univ :=
    hlc.antitoneOn_deriv fun x _ => (hlogd x).differentiableAt
  have hratio : ∀ t x, t ≤ x → deriv f x / f x ≤ deriv f t / f t := fun t x htx => by
    have h := hanti (mem_univ t) (mem_univ x) htx
    rwa [(hlogd t).deriv, (hlogd x).deriv] at h
  -- the key inequality `f'(x)F(x) ≤ f(x)²`
  have key : ∀ x, deriv f x * F x ≤ f x ^ 2 := by
    intro x
    set c := deriv f x / f x with hc
    set k : ℝ → ℝ := fun t => f t - c * F t with hk
    have hkd : ∀ t, HasDerivAt k (deriv f t - c * f t) t := fun t =>
      (hfd t).hasDerivAt.sub ((hF t).const_mul c)
    have hmono : MonotoneOn k (Iic x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Iic x)
        (fun t _ => (hkd t).continuousAt.continuousWithinAt)
        (fun t _ => (hkd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Iic] at ht
      rw [(hkd t).deriv]
      have h1 := hratio t x (le_of_lt ht)
      have h2 : c * f t ≤ deriv f t := by
        rwa [le_div_iff₀ (hfpos t)] at h1
      linarith
    have hkx : 0 ≤ k x := by
      have hlim : Tendsto (fun t => -c * F t) atBot (𝓝 0) := by
        simpa using hF0.const_mul (-c)
      refine le_of_tendsto hlim ?_
      filter_upwards [eventually_le_atBot x] with t ht
      have := hmono ht (Set.mem_Iic.2 le_rfl) ht
      simp only [hk] at this ⊢
      linarith [hfpos t]
    have hx := hfpos x
    simp only [hk, hc] at hkx
    have : deriv f x / f x * F x ≤ f x := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hx] at this
    nlinarith
  -- `(log F)' = f/F` is decreasing
  have hlF : ∀ x, HasDerivAt (fun s => Real.log (F s)) (f x / F x) x := fun x =>
    (hF x).log (hFpos x).ne'
  have hq : ∀ x, HasDerivAt (fun s => f s / F s)
      ((deriv f x * F x - f x * f x) / F x ^ 2) x := fun x =>
    (hfd x).hasDerivAt.div (hF x) (hFpos x).ne'
  have hqa : Antitone fun s => f s / F s := by
    refine antitone_of_deriv_nonpos (fun x => (hq x).differentiableAt) fun x => ?_
    rw [(hq x).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    nlinarith [key x]
  have hderiv : deriv (fun s => Real.log (F s)) = fun s => f s / F s :=
    funext fun x => (hlF x).deriv
  refine AntitoneOn.concaveOn_of_deriv convex_univ
    (fun x _ => (hlF x).continuousAt.continuousWithinAt)
    (fun x _ => (hlF x).differentiableAt.differentiableWithinAt) ?_
  rw [hderiv]
  exact hqa.antitoneOn _

/-- Hansen, §25.5, footnote 4, p. 816: the standard normal density is log concave (its log has
derivative `−x`, which is decreasing). -/
theorem lik_normal_logconcave : ConcaveOn ℝ univ fun x => Real.log (normPDF x) := by
  have hd : ∀ x, HasDerivAt (fun s => Real.log (normPDF s)) (-x) x := fun x => by
    have h := (ncdf_hasDerivAt_pdf x).log (ncdf_pdf_pos x).ne'
    convert h using 1
    field_simp [(ncdf_pdf_pos x).ne']
  refine AntitoneOn.concaveOn_of_deriv convex_univ
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
  have e : deriv (fun s => Real.log (normPDF s)) = fun x => -x := funext fun x => (hd x).deriv
  rw [e]
  exact fun a _ b _ hab => neg_le_neg hab

/-- Hansen, §25.5, footnote 4, p. 816, corrected: `log φ(x) = −½ log(2π) − x²/2`. -/
theorem lik_footnote_4 (x : ℝ) :
    Real.log (normPDF x) = -(1 / 2) * Real.log (2 * Real.pi) - x ^ 2 / 2 := by
  rw [ncdf_pdf_eq, Real.log_mul (inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne')
    (Real.exp_pos _).ne', Real.log_inv, Real.log_exp, Real.log_sqrt (by positivity)]
  ring

/-- **Printed error**, Hansen, footnote 4, p. 816: "`log φ(x) = −log(2π) − x²/2`" is false at
every `x` (the constant is `−½ log(2π)`, `lik_footnote_4`); the concavity claim is unaffected. -/
theorem lik_footnote_4_printed_false (x : ℝ) :
    Real.log (normPDF x) ≠ -Real.log (2 * Real.pi) - x ^ 2 / 2 := by
  rw [lik_footnote_4]
  have h : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
  intro he
  linarith

/-- Hansen, §25.5, p. 816: "`φ(x)` is log concave, implying that `Φ(x)` is log concave" — the
instance of `lik_logconcave_cdf` with `f = φ`, `F = Φ` (it also follows from F3's strict
version `mills_logCdf_strictConcaveOn`). -/
theorem lik_probit_logconcave : ConcaveOn ℝ univ fun x => Real.log (normCDF x) :=
  lik_logconcave_cdf ncdf_pdf_pos (fun x => (ncdf_hasDerivAt_pdf x).differentiableAt)
    lik_normal_logconcave ncdf_hasDerivAt ncdf_pos ncdf_tendsto_atBot

/-! ### (25.6)–(25.7): score and Hessian -/

/-- **Hansen, (25.6)**, p. 817: if `(log G)' = h`, the log likelihood has derivative
`Sₙ(β)'·d = Σᵢ h(Zᵢ'β)Zᵢ'd`, i.e. the score is `Sₙ(β) = Σᵢ Zᵢ h(Zᵢ'β)`. -/
theorem eq_25_6 {n k : ℕ} {G h : ℝ → ℝ} (hh : ∀ t, HasDerivAt (fun s => Real.log (G s)) (h t) t)
    (ws : Fin n → Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    HasFDerivAt (logLik G ws) (∑ i, h (zOf (ws i) ⬝ᵥ β) • logitL (zOf (ws i))) β := by
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun b => Real.log (G (zOf (ws i) ⬝ᵥ b)))
        (h (zOf (ws i) ⬝ᵥ β) • logitL (zOf (ws i))) β := fun i _ => by
    have e : (ContinuousLinearMap.toSpanSingleton ℝ (h (zOf (ws i) ⬝ᵥ β))).comp
        (logitL (zOf (ws i))) = h (zOf (ws i) ⬝ᵥ β) • logitL (zOf (ws i)) :=
      ContinuousLinearMap.ext fun d => by simp [mul_comm]
    have hc := (hh (zOf (ws i) ⬝ᵥ β)).hasFDerivAt.comp β (logitL (zOf (ws i))).hasFDerivAt
    exact hc.congr_fderiv e
  have := HasFDerivAt.fun_sum hi
  exact this

/-- The score in coordinate `j`: `Sₙ(β)ⱼ = Σᵢ h(Zᵢ'β)Zᵢⱼ`. -/
theorem lik_score_apply {n k : ℕ} (h : ℝ → ℝ) (ws : Fin n → Bool × (Fin k → ℝ))
    (β : Fin k → ℝ) (j : Fin k) :
    (∑ i, h (zOf (ws i) ⬝ᵥ β) • logitL (zOf (ws i))) (Pi.single j 1) =
      ∑ i, h (zOf (ws i) ⬝ᵥ β) * zOf (ws i) j := by
  simp [logitL_single]

/-- **Hansen, (25.7)**, p. 817: if `h' = −H`, the `j`-th score coordinate has derivative
`−Σᵢ H(Zᵢ'β)Xᵢⱼ Xᵢ'·d`: the Hessian is `−Hₙ(β)` with `Hₙ(β) = Σᵢ XᵢXᵢ'H(Zᵢ'β)` (using
`ZᵢⱼZᵢ = XᵢⱼXᵢ`). -/
theorem eq_25_7 {n k : ℕ} {h H : ℝ → ℝ} (hH : ∀ t, HasDerivAt h (-H t) t)
    (ws : Fin n → Bool × (Fin k → ℝ)) (β : Fin k → ℝ) (j : Fin k) :
    HasFDerivAt (fun b => ∑ i, h (zOf (ws i) ⬝ᵥ b) * zOf (ws i) j)
      (-∑ i, (H (zOf (ws i) ⬝ᵥ β) * (ws i).2 j) • logitL (ws i).2) β := by
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun b => h (zOf (ws i) ⬝ᵥ b) * zOf (ws i) j)
        (-((H (zOf (ws i) ⬝ᵥ β) * (ws i).2 j) • logitL (ws i).2)) β := fun i _ => by
    have hc := ((hH (zOf (ws i) ⬝ᵥ β)).hasFDerivAt.comp β
      (logitL (zOf (ws i))).hasFDerivAt).mul_const (zOf (ws i) j)
    refine hc.congr_fderiv (ContinuousLinearMap.ext fun d => ?_)
    have hz : zOf (ws i) ⬝ᵥ d * zOf (ws i) j = (ws i).2 ⬝ᵥ d * (ws i).2 j := by
      unfold zOf
      split_ifs <;> simp
    simp [logitL_apply]
    linear_combination (H (zOf (ws i) ⬝ᵥ β)) * hz
  have := HasFDerivAt.fun_sum hi
  rw [← Finset.sum_neg_distrib]
  exact this

/-- Hansen, §25.5, p. 817 (Exercise 25.7(b)): `δ'Hₙ(β)δ = Σᵢ H(Zᵢ'β)(Xᵢ'δ)²`, which is `≥ 0`
when `H ≥ 0` and `> 0` for `δ ≠ 0` when `H > 0` and the regressors span `ℝᵏ`; so `H > 0`
gives `Hₙ(β) > 0` globally in `β`. -/
theorem lik_hessian_quad {n k : ℕ} (H : ℝ → ℝ) (ws : Fin n → Bool × (Fin k → ℝ))
    (β δ : Fin k → ℝ) :
    ∑ j, δ j * ∑ i, H (zOf (ws i) ⬝ᵥ β) * (ws i).2 j * ((ws i).2 ⬝ᵥ δ) =
        ∑ i, H (zOf (ws i) ⬝ᵥ β) * ((ws i).2 ⬝ᵥ δ) ^ 2 ∧
      ((∀ t, 0 ≤ H t) → 0 ≤ ∑ i, H (zOf (ws i) ⬝ᵥ β) * ((ws i).2 ⬝ᵥ δ) ^ 2) ∧
      ((∀ t, 0 < H t) → (∃ i, (ws i).2 ⬝ᵥ δ ≠ 0) →
        0 < ∑ i, H (zOf (ws i) ⬝ᵥ β) * ((ws i).2 ⬝ᵥ δ) ^ 2) := by
  refine ⟨?_, fun hH => Finset.sum_nonneg fun i _ => mul_nonneg (hH _) (sq_nonneg _),
    fun hH ⟨i₀, hi₀⟩ => ?_⟩
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ j, δ j * (H (zOf (ws i) ⬝ᵥ β) * (ws i).2 j * ((ws i).2 ⬝ᵥ δ)) =
        H (zOf (ws i) ⬝ᵥ β) * ((ws i).2 ⬝ᵥ δ) * ∑ j, (ws i).2 j * δ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, sq]
    simp only [dotProduct]
    ring
  · refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i =>
      H (zOf (ws i) ⬝ᵥ β) * ((ws i).2 ⬝ᵥ δ) ^ 2)
      (fun i _ => mul_nonneg (hH _).le (sq_nonneg _)) (Finset.mem_univ i₀))
    exact mul_pos (hH _) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi₀)))

/-! ### Global concavity and uniqueness of the MLE -/

/-- Hansen, §25.5, p. 816: `H = −(log G)'' ≥ 0` makes `log G` concave. -/
theorem lik_logG_concave {G h H : ℝ → ℝ}
    (hh : ∀ t, HasDerivAt (fun s => Real.log (G s)) (h t) t) (hH : ∀ t, HasDerivAt h (-H t) t)
    (hpos : ∀ t, 0 ≤ H t) : ConcaveOn ℝ univ fun t => Real.log (G t) := by
  have hd : deriv (fun s => Real.log (G s)) = h := funext fun t => (hh t).deriv
  refine AntitoneOn.concaveOn_of_deriv convex_univ
    (fun t _ => (hh t).continuousAt.continuousWithinAt)
    (fun t _ => (hh t).differentiableAt.differentiableWithinAt) ?_
  rw [hd]
  refine (antitone_of_deriv_nonpos (fun t => (hH t).differentiableAt) fun t => ?_).antitoneOn _
  rw [(hH t).deriv]
  linarith [hpos t]

/-- Hansen, §25.5, p. 817: `H > 0` makes `log G` strictly concave. -/
theorem lik_logG_strictConcave {G h H : ℝ → ℝ}
    (hh : ∀ t, HasDerivAt (fun s => Real.log (G s)) (h t) t) (hH : ∀ t, HasDerivAt h (-H t) t)
    (hpos : ∀ t, 0 < H t) : StrictConcaveOn ℝ univ fun t => Real.log (G t) := by
  have hd : deriv (fun s => Real.log (G s)) = h := funext fun t => (hh t).deriv
  refine StrictAntiOn.strictConcaveOn_of_deriv convex_univ
    (fun t _ => (hh t).continuousAt.continuousWithinAt) ?_
  rw [hd]
  refine (strictAnti_of_deriv_neg fun t => ?_).strictAntiOn _
  rw [(hH t).deriv]
  linarith [hpos t]

/-- **Hansen, §25.5**, p. 817 (Exercise 25.7(c)): if `log G` is concave (as when `H ≥ 0`,
`lik_logG_concave`), the log likelihood `ℓₙ(β)` is globally concave in `β`. -/
theorem lik_logLik_concave {n k : ℕ} {G : ℝ → ℝ}
    (hg : ConcaveOn ℝ univ fun t => Real.log (G t)) (ws : Fin n → Bool × (Fin k → ℝ)) :
    ConcaveOn ℝ univ (logLik G ws) := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  simp only [logLik, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have := hg.2 (mem_univ (zOf (ws i) ⬝ᵥ a)) (mem_univ (zOf (ws i) ⬝ᵥ b)) hs ht hst
  simp only [smul_eq_mul] at this
  rwa [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-- A strictly concave `log G` makes the average of `ℓₙ` at two points strictly smaller than its
value at the midpoint, if some regressor separates them. -/
theorem lik_logLik_mid {n k : ℕ} {G : ℝ → ℝ}
    (hg : StrictConcaveOn ℝ univ fun t => Real.log (G t)) (ws : Fin n → Bool × (Fin k → ℝ))
    {β₁ β₂ : Fin k → ℝ} (hsep : ∃ i, (ws i).2 ⬝ᵥ (β₁ - β₂) ≠ 0) :
    (1 / 2 : ℝ) * logLik G ws β₁ + (1 / 2 : ℝ) * logLik G ws β₂ <
      logLik G ws ((1 / 2 : ℝ) • β₁ + (1 / 2 : ℝ) • β₂) := by
  obtain ⟨i₀, hi₀⟩ := hsep
  simp only [logLik, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (1 / 2 : ℝ) * Real.log (G (zOf (ws i) ⬝ᵥ β₁)) +
          (1 / 2 : ℝ) * Real.log (G (zOf (ws i) ⬝ᵥ β₂)) ≤
        Real.log (G (zOf (ws i) ⬝ᵥ ((1 / 2 : ℝ) • β₁ + (1 / 2 : ℝ) • β₂))) := fun i _ => by
    have := hg.concaveOn.2 (mem_univ (zOf (ws i) ⬝ᵥ β₁)) (mem_univ (zOf (ws i) ⬝ᵥ β₂))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    rwa [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  refine Finset.sum_lt_sum hle ⟨i₀, Finset.mem_univ _, ?_⟩
  have hne : zOf (ws i₀) ⬝ᵥ β₁ ≠ zOf (ws i₀) ⬝ᵥ β₂ := by
    intro he
    apply hi₀
    have h0 : zOf (ws i₀) ⬝ᵥ (β₁ - β₂) = 0 := by rw [dotProduct_sub, he, sub_self]
    have h1 := lik_zOf_sq (ws i₀) (β₁ - β₂)
    rw [h0] at h1
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by rw [← h1]; norm_num)
  have := hg.2 (mem_univ (zOf (ws i₀) ⬝ᵥ β₁)) (mem_univ (zOf (ws i₀) ⬝ᵥ β₂)) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at this
  rwa [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-- **Hansen, §25.5**, p. 817: with `log G` strictly concave and regressors spanning `ℝᵏ`
(`Xᵢ'δ ≠ 0` for some `i` whenever `δ ≠ 0`), the maximiser of `ℓₙ(β)` is unique. -/
theorem lik_mle_unique {n k : ℕ} {G : ℝ → ℝ}
    (hg : StrictConcaveOn ℝ univ fun t => Real.log (G t)) (ws : Fin n → Bool × (Fin k → ℝ))
    (hspan : ∀ δ : Fin k → ℝ, δ ≠ 0 → ∃ i, (ws i).2 ⬝ᵥ δ ≠ 0) {β₁ β₂ : Fin k → ℝ}
    (h₁ : IsMaxOn (logLik G ws) univ β₁) (h₂ : IsMaxOn (logLik G ws) univ β₂) : β₁ = β₂ := by
  by_contra hne
  have hlt := lik_logLik_mid hg ws (hspan (β₁ - β₂) (sub_ne_zero.2 hne))
  have e1 := isMaxOn_iff.1 h₁ β₂ (mem_univ _)
  have e2 := isMaxOn_iff.1 h₂ β₁ (mem_univ _)
  have e3 := isMaxOn_iff.1 h₁ ((1 / 2 : ℝ) • β₁ + (1 / 2 : ℝ) • β₂) (mem_univ _)
  linarith

/-- **Hansen, §25.5**, p. 817: the logit log likelihood `ℓₙ^logit(β)` is globally concave and,
with spanning regressors, has at most one maximiser `β̂_logit` (`H_logit > 0`). -/
theorem lik_logit_concave {n k : ℕ} (ws : Fin n → Bool × (Fin k → ℝ)) :
    StrictConcaveOn ℝ univ (fun t => Real.log (Real.sigmoid t)) ∧
      ConcaveOn ℝ univ (logLik Real.sigmoid ws) ∧
      ((∀ δ : Fin k → ℝ, δ ≠ 0 → ∃ i, (ws i).2 ⬝ᵥ δ ≠ 0) → ∀ β₁ β₂,
        IsMaxOn (logLik Real.sigmoid ws) univ β₁ → IsMaxOn (logLik Real.sigmoid ws) univ β₂ →
          β₁ = β₂) := by
  have hs : StrictConcaveOn ℝ univ (fun t => Real.log (Real.sigmoid t)) :=
    lik_logG_strictConcave (fun t => (lik_logit_h t).2.1) (fun t => (lik_logit_h t).2.2.1)
      fun t => (lik_logit_h t).2.2.2.1
  exact ⟨hs, lik_logLik_concave hs.concaveOn ws,
    fun hspan β₁ β₂ h₁ h₂ => lik_mle_unique hs ws hspan h₁ h₂⟩

/-- **Hansen, §25.5**, p. 817: the probit log likelihood `ℓₙ^probit(β)` is globally concave and,
with spanning regressors, has at most one maximiser `β̂_probit` (`H_probit > 0`, F3). -/
theorem lik_probit_concave {n k : ℕ} (ws : Fin n → Bool × (Fin k → ℝ)) :
    StrictConcaveOn ℝ univ (fun t => Real.log (normCDF t)) ∧
      ConcaveOn ℝ univ (logLik normCDF ws) ∧
      ((∀ δ : Fin k → ℝ, δ ≠ 0 → ∃ i, (ws i).2 ⬝ᵥ δ ≠ 0) → ∀ β₁ β₂,
        IsMaxOn (logLik normCDF ws) univ β₁ → IsMaxOn (logLik normCDF ws) univ β₂ →
          β₁ = β₂) := by
  have hs : StrictConcaveOn ℝ univ (fun t => Real.log (normCDF t)) :=
    lik_logG_strictConcave (fun t => (lik_probit_h t).1) (fun t => (lik_probit_h t).2.2.1)
      fun t => (lik_probit_h t).2.2.2.1
  exact ⟨hs, lik_logLik_concave hs.concaveOn ws,
    fun hspan β₁ β₂ h₁ h₂ => lik_mle_unique hs ws hspan h₁ h₂⟩

end Hansen.BinaryChoice
