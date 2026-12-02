/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYMaximumLikelihoodExamples.Truncated

/-!
# The Tobit model (Hayashi, §8.3, pp. 518–521)

The censored regression `y_t* = x_t'β₀ + ε_t`, `ε_t | x_t ~ N(0, σ₀²)`, `y_t = max{y_t*, c}`.

* `eq_8_3_3`: (8.3.2) is `y = max{y*, c}`; `eq_8_3_5`: `Prob(y* ≤ c | x) = Φ((c − x'β₀)/σ₀)`.
* `tobitDens`, `eq_8_3_6`: the density of `y` is `σ⁻¹φ((y − x'β)/σ)` on `(c, ∞)` and a mass
  `Φ((c − x'β)/σ)` at `c`, i.e. `tobitDens` is the density of the law of `max{y*, c}` with respect
  to Lebesgue measure on `(c, ∞)` plus a unit atom at `c`; `eq_8_3_7`: `D = 1` iff `y = c`.
* `eq_8_3_8`, `eq_8_3_9`: the log likelihood and the split of `Qₙ` into nonlimit and limit
  observations; `eq_8_3_10`: the reparameterisation `δ = β/σ`, `γ = 1/σ`.
* `tobit_concave` (p. 520, Olsen 1978): the reparameterised log likelihood is concave in `(δ, γ)`
  on `γ > 0` (Ch 7's `nr_logFt_concave` and F3's `mills_logCdf_strictConcaveOn`).
* `eq_8_3_11`, `eq_8_3_12`: the score and Hessian as Fréchet derivatives;
  `tobit_quad` gives the quadratic form of the Hessian.

Not formalised: the consistency and asymptotic normality of Tobit ML, which Hayashi does not
verify (p. 520, citing Amemiya 1973 for fixed bounded regressors).
-/

namespace Hayashi.MaximumLikelihoodExamples

open MeasureTheory Matrix Filter Topology ProbabilityTheory Metric NNReal
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators
open Hayashi.ExtremumEstimators
open scoped ENNReal

/-- **Hayashi, (8.3.2)–(8.3.3)**, p. 518: `y = y*` if `y* > c` and `y = c` if `y* ≤ c`, i.e.
`y = max{y*, c}`. -/
theorem eq_8_3_3 (ys c : ℝ) : (if c < ys then ys else c) = max ys c := by
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.1 h)).symm

/-- **Hayashi, (8.3.5)**, p. 519: `Prob(y* ≤ c | x) = Φ((c − x'β₀)/σ₀)` for
`y* | x ~ N(x'β₀, σ₀²)` (F3 `tn_prob_Iic`). -/
theorem eq_8_3_5 {K : ℕ} (x β : Fin K → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    (gaussianReal (x ⬝ᵥ β) v).real (Set.Iic c) = normCDF ((c - x ⬝ᵥ β) / √(v : ℝ)) :=
  tn_prob_Iic _ hv c

/-- Hayashi, (8.3.6), p. 519: the Tobit density `[σ⁻¹φ((y − x'β)/σ)]^(1−D)[Φ((c − x'β)/σ)]^D`,
`D = 1` exactly when `y = c` (for `y ≥ c`), `θ = (β, σ²)`. -/
noncomputable def tobitDens {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (θ : (Fin K → ℝ) × ℝ) : ℝ :=
  if c < w.1 then (√θ.2)⁻¹ * normPDF ((w.1 - w.2 ⬝ᵥ θ.1) / √θ.2)
  else normCDF ((c - w.2 ⬝ᵥ θ.1) / √θ.2)

/-- **Hayashi, (8.3.7)**, p. 519: for `y = max{y*, c}`, the dummy `D = 1` iff `y = c` iff
`y* ≤ c`, and `D = 0` iff `y > c` iff `y* > c`. -/
theorem eq_8_3_7 (ys c : ℝ) : (¬ c < max ys c ↔ max ys c = c) ∧ (max ys c = c ↔ ys ≤ c) := by
  constructor
  · constructor
    · intro h
      exact le_antisymm (not_lt.1 h) (le_max_right _ _)
    · intro h
      rw [h]
      exact lt_irrefl c
  · exact max_eq_right_iff

/-- **Hayashi, (8.3.4)–(8.3.6)**, pp. 518–519: if `y* | x ~ N(x'β, σ²)`, then the law of
`y = max{y*, c}` has density `tobitDens` with respect to Lebesgue measure on `(c, ∞)` plus a unit
atom at `c`: for every nonnegative measurable `g`,
`E g(max{y*, c}) = ∫_{(c,∞)} σ⁻¹φ((y − x'β)/σ)g(y) dy + Φ((c − x'β)/σ)g(c)`. -/
theorem eq_8_3_6 {K : ℕ} (c : ℝ) (x : Fin K → ℝ) {θ : (Fin K → ℝ) × ℝ} (hσ : 0 < θ.2)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, g (max t c) ∂(gaussianReal (x ⬝ᵥ θ.1) θ.2.toNNReal) =
      ∫⁻ y, ENNReal.ofReal (tobitDens c (y, x) θ) * g y
        ∂(volume.restrict (Set.Ioi c) + Measure.dirac c) := by
  have hv : θ.2.toNNReal ≠ 0 := by simpa using hσ
  have hs : 0 < √θ.2 := Real.sqrt_pos.2 hσ
  have hsq : √(θ.2.toNNReal : ℝ) = √θ.2 := by rw [Real.coe_toNNReal _ hσ.le]
  have hpdf : ∀ y, gaussianPDF (x ⬝ᵥ θ.1) θ.2.toNNReal y =
      ENNReal.ofReal ((√θ.2)⁻¹ * normPDF ((y - x ⬝ᵥ θ.1) / √θ.2)) := fun y => by
    rw [gaussianPDF]
    congr 1
    have := (eq_8_2_9 (x ⬝ᵥ θ.1) y hs).2
    rwa [Real.sq_sqrt hσ.le] at this
  have hgm : Measurable fun t => g (max t c) := hg.comp (measurable_id.max measurable_const)
  rw [lintegral_add_measure, lintegral_dirac]
  simp only [tobitDens, lt_irrefl, ↓reduceIte]
  rw [← lintegral_add_compl (fun t => g (max t c)) (measurableSet_Iic (a := c)),
    Set.compl_Iic, add_comm]
  congr 1
  · rw [gaussianReal_of_var_ne_zero _ hv, restrict_withDensity measurableSet_Ioi,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hgm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy' : c < y := hy
    simp only [Pi.mul_apply, hpdf, max_eq_left hy'.le, hy', ↓reduceIte]
  · rw [setLIntegral_congr_fun measurableSet_Iic (fun t ht => by
      rw [max_eq_right (Set.mem_Iic.1 ht)]), setLIntegral_const, mul_comm]
    congr 1
    rw [← ofReal_measureReal, tn_prob_Iic _ hv c, hsq]

/-- The log of the normal part of the Tobit density is Ch 7's `nrLogF`:
`log[σ⁻¹φ((y − x'β)/σ)] = −½log(2π) − ½log σ² − (y − x'β)²/(2σ²)`. -/
theorem tobit_log_pdf {K : ℕ} (w : ℝ × (Fin K → ℝ)) {θ : (Fin K → ℝ) × ℝ} (hσ : 0 < θ.2) :
    Real.log ((√θ.2)⁻¹ * normPDF ((w.1 - w.2 ⬝ᵥ θ.1) / √θ.2)) = nrLogF w θ := by
  have hs : 0 < √θ.2 := Real.sqrt_pos.2 hσ
  have h2π : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hsq : √θ.2 ^ 2 = θ.2 := Real.sq_sqrt hσ.le
  rw [Real.log_mul (inv_pos.2 hs).ne' (ncdf_pdf_pos _).ne', Real.log_inv, ncdf_pdf_eq,
    Real.log_mul (inv_pos.2 h2π).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_inv,
    Real.log_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.log_sqrt hσ.le, nrLogF, div_pow,
    hsq]
  ring

/-- Hayashi, (8.3.8), p. 519: the Tobit log likelihood
`(1 − D) log[σ⁻¹φ((y − x'β)/σ)] + D log Φ((c − x'β)/σ)`, the nonlimit part being Ch 7's
`nrLogF`. -/
noncomputable def tobitLogF {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (θ : (Fin K → ℝ) × ℝ) : ℝ :=
  if c < w.1 then nrLogF w θ else Real.log (normCDF ((c - w.2 ⬝ᵥ θ.1) / √θ.2))

/-- **Hayashi, (8.3.8)**, p. 519: `log f(y | x; β, σ²)` of (8.3.6) is `tobitLogF`. -/
theorem eq_8_3_8 {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) {θ : (Fin K → ℝ) × ℝ} (hσ : 0 < θ.2) :
    Real.log (tobitDens c w θ) = tobitLogF c w θ := by
  unfold tobitDens tobitLogF
  split_ifs
  · exact tobit_log_pdf w hσ
  · rfl

/-- **Hayashi, (8.3.9)**, p. 519: the Tobit average log likelihood splits into the nonlimit
observations (`y_t > c`) and the limit observations (`y_t = c`). -/
theorem eq_8_3_9 {K : ℕ} (c : ℝ) (y : ℕ → ℝ) (x : ℕ → Fin K → ℝ) (n : ℕ)
    (θ : (Fin K → ℝ) × ℝ) :
    (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, tobitLogF c (y t, x t) θ =
      (n : ℝ)⁻¹ * ∑ t ∈ (Finset.range n).filter (fun t => c < y t), nrLogF (y t, x t) θ +
        (n : ℝ)⁻¹ * ∑ t ∈ (Finset.range n).filter (fun t => ¬ c < y t),
          Real.log (normCDF ((c - x t ⬝ᵥ θ.1) / √θ.2)) := by
  rw [← mul_add]
  congr 1
  simp only [tobitLogF]
  exact Finset.sum_ite _ _

/-- Hayashi, (8.3.10), p. 519: the reparameterised Tobit log likelihood
`(1 − D){−½log(2π) + log γ − ½(γy − x'δ)²} + D log Φ(γc − x'δ)`. -/
noncomputable def tobitLogFt {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l : Fin (K + 1) → ℝ) : ℝ :=
  if c < w.1 then nrLogFt w l else Real.log (normCDF (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l))

/-- **Hayashi, (8.3.10)**, p. 519: with `β = δ/γ`, `σ² = 1/γ²`, the log likelihood (8.3.8) at
`(β, σ²)` is (8.3.10) at `(δ, γ)` for `γ > 0`. -/
theorem eq_8_3_10 {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) {l : Fin (K + 1) → ℝ}
    (hl : 0 < l (Fin.last K)) : tobitLogF c w (nrTauInv l) = tobitLogFt c w l := by
  unfold tobitLogF tobitLogFt
  split_ifs
  · exact eq_7_2_7 w hl
  · have hs : √(nrTauInv l).2 = 1 / l (Fin.last K) := by
      simp only [nrTauInv]
      rw [one_div, Real.sqrt_inv, Real.sqrt_sq hl.le, one_div]
    have e : w.2 ⬝ᵥ (nrTauInv l).1 = (w.2 ⬝ᵥ Fin.init l) / l (Fin.last K) := by
      simp only [nrTauInv, dotProduct, Fin.init]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, e]
    congr 2
    have := hl.ne'
    field_simp

/-- **Hayashi, p. 520 (Olsen 1978)**: the reparameterised Tobit log likelihood (8.3.10) is
concave in `(δ, γ)` on `γ > 0`: for `y > c` it is the concave normal-regression log likelihood
(Example 7.7, Ch 7's `nr_logFt_concave`); for `y = c` it is `log Φ` (concave, Example 7.6, F3's
`mills_logCdf_strictConcaveOn`) of the linear function `γc − x'δ`. -/
theorem tobit_concave {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) :
    ConcaveOn ℝ {l : Fin (K + 1) → ℝ | 0 < l (Fin.last K)} (tobitLogFt c w) := by
  have hΛ : Convex ℝ {l : Fin (K + 1) → ℝ | 0 < l (Fin.last K)} :=
    (convex_Ioi (0 : ℝ)).is_linear_preimage (LinearMap.proj (Fin.last K)).isLinear
  by_cases h : c < w.1
  · exact (nr_logFt_concave w).congr fun l _ => by simp only [tobitLogFt, h, ↓reduceIte]
  · refine ⟨hΛ, fun a _ b _ s t hs ht hst => ?_⟩
    have hc := mills_logCdf_strictConcaveOn.concaveOn.2 (Set.mem_univ
      (a (Fin.last K) * c - w.2 ⬝ᵥ Fin.init a)) (Set.mem_univ
      (b (Fin.last K) * c - w.2 ⬝ᵥ Fin.init b)) hs ht hst
    simp only [tobitLogFt, h, ↓reduceIte, smul_eq_mul] at hc ⊢
    have e : (s • a + t • b) (Fin.last K) * c - w.2 ⬝ᵥ Fin.init (s • a + t • b) =
        s * (a (Fin.last K) * c - w.2 ⬝ᵥ Fin.init a) +
          t * (b (Fin.last K) * c - w.2 ⬝ᵥ Fin.init b) := by
      rw [show Fin.init (s • a + t • b) = s • Fin.init a + t • Fin.init b from rfl,
        dotProduct_add, dotProduct_smul, dotProduct_smul, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [e]
    exact hc

/-! ### Score and Hessian -/

/-- `λ(t) = φ(−t)/Φ(−t)`: the derivative of `log Φ(−t)` is `−λ(t)`. -/
theorem tobit_hasDerivAt_logcdf (t : ℝ) :
    HasDerivAt (fun s => Real.log (normCDF (-s))) (-millsUpper t) t := by
  have h := (mills_hasDerivAt_logCdf (-t)).comp t (hasDerivAt_neg t)
  convert h using 1
  · rfl
  · rw [ncdf_millsUpper_eq]
    ring

/-- Hayashi, (8.3.11), p. 520: the Tobit score, `s = (1 − D)[−(u'λ)u + γ⁻¹e] + D·λ(−v)(−x', c)'`
with `v = γc − x'δ = −k'λ`, `u = (x', −y)'`, `e = (0', 1)'`, `k = (x', −c)'`. -/
noncomputable def tobitS {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l : Fin (K + 1) → ℝ) :
    Fin (K + 1) → ℝ :=
  if c < w.1 then (-(truncU w ⬝ᵥ l)) • truncU w + (l (Fin.last K))⁻¹ • truncE K
  else (-millsUpper (truncK c w.2 ⬝ᵥ l)) • truncK c w.2

/-- **Hayashi, (8.3.11)**, p. 520: for `γ > 0`, `λ ↦ log f̃(y | x; λ)` has Fréchet derivative
`h ↦ s(w; λ)'h`; for a limit observation `s = λ(−v)(−x', c)'`, `λ(−v) = φ(v)/Φ(v)`. -/
theorem eq_8_3_11 {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) {l : Fin (K + 1) → ℝ}
    (hl : 0 < l (Fin.last K)) :
    HasFDerivAt (tobitLogFt c w) (logitL (tobitS c w l)) l ∧
      (¬ c < w.1 → tobitS c w l = millsUpper (-(l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l)) •
        (Fin.snoc (-w.2) c : Fin (K + 1) → ℝ)) := by
  refine ⟨?_, fun h => ?_⟩
  · by_cases h : c < w.1
    · have hlog : HasFDerivAt (fun l => Real.log (truncE K ⬝ᵥ l))
          ((truncE K ⬝ᵥ l)⁻¹ • logitL (truncE K)) l :=
        (Real.hasDerivAt_log (by rw [trunc_e_dot]; exact hl.ne')).comp_hasFDerivAt l
          (logitL (truncE K)).hasFDerivAt
      have hq : HasFDerivAt (fun l => -(1 / 2) * (truncU w ⬝ᵥ l) ^ 2)
          ((-(truncU w ⬝ᵥ l)) • logitL (truncU w)) l := by
        have hd : HasDerivAt (fun t : ℝ => -(1 / 2) * t ^ 2) (-(truncU w ⬝ᵥ l))
            (logitL (truncU w) l) := by
          convert ((hasDerivAt_pow 2 (logitL (truncU w) l)).const_mul (-(1 / 2))) using 1
          rw [logitL_apply]
          ring
        exact hd.comp_hasFDerivAt l (logitL (truncU w)).hasFDerivAt
      have hh := (hlog.const_add (-(1 / 2) * Real.log (2 * Real.pi))).add hq
      convert hh using 1
      · funext l'
        simp only [tobitLogFt, h, ↓reduceIte, Pi.add_apply, nrLogFt, trunc_e_dot, trunc_u_dot,
          neg_sq]
        ring
      · ext h'
        simp only [tobitS, h, ↓reduceIte, logitL_apply, _root_.add_apply, _root_.smul_apply,
          smul_eq_mul, add_dotProduct, smul_dotProduct, trunc_e_dot]
        ring
    · have hd := (tobit_hasDerivAt_logcdf (logitL (truncK c w.2) l)).comp_hasFDerivAt l
        (logitL (truncK c w.2)).hasFDerivAt
      convert hd using 1
      · funext l'
        simp only [tobitLogFt, h, ↓reduceIte, Function.comp_apply, logitL_apply, trunc_k_dot]
      · ext h'
        simp only [tobitS, h, ↓reduceIte, logitL_apply, _root_.smul_apply, smul_eq_mul,
          smul_dotProduct]
  · simp only [tobitS, h, ↓reduceIte]
    rw [trunc_k_dot, neg_neg]
    ext i
    induction i using Fin.lastCases with
    | last => simp [truncK]
    | cast j => simp [truncK]

/-- Hayashi, (8.3.12), p. 520: the Tobit Hessian,
`H = −(1 − D)[uu' + γ⁻²ee'] − D·λ(−v)[λ(−v) + v]kk'`, `v = −k'λ`. -/
noncomputable def tobitH {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l : Fin (K + 1) → ℝ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  if c < w.1 then
    -vecMulVec (truncU w) (truncU w) - ((l (Fin.last K))⁻¹ ^ 2) • vecMulVec (truncE K) (truncE K)
  else -(millsUpper (truncK c w.2 ⬝ᵥ l) * (millsUpper (truncK c w.2 ⬝ᵥ l) -
    truncK c w.2 ⬝ᵥ l)) • vecMulVec (truncK c w.2) (truncK c w.2)

/-- **Hayashi, (8.3.12)**, p. 520: for `γ > 0`, each score element has Fréchet derivative
`h ↦ (row i of H)'h`. -/
theorem eq_8_3_12 {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) {l : Fin (K + 1) → ℝ}
    (hl : 0 < l (Fin.last K)) (i : Fin (K + 1)) :
    HasFDerivAt (fun l => tobitS c w l i) (logitL (tobitH c w l i)) l := by
  by_cases h : c < w.1
  · have hq : HasFDerivAt (fun l => -(truncU w ⬝ᵥ l) * truncU w i)
        ((-(truncU w i)) • logitL (truncU w)) l := by
      have hd : HasDerivAt (fun t : ℝ => -t * truncU w i) (-(truncU w i))
          (logitL (truncU w) l) := by
        simpa using ((hasDerivAt_id (logitL (truncU w) l)).neg.mul_const (truncU w i))
      exact hd.comp_hasFDerivAt l (logitL (truncU w)).hasFDerivAt
    have hinv : HasFDerivAt (fun l => (truncE K ⬝ᵥ l)⁻¹ * truncE K i)
        ((-((truncE K ⬝ᵥ l) ^ 2)⁻¹ * truncE K i) • logitL (truncE K)) l :=
      ((hasDerivAt_inv (by rw [trunc_e_dot]; exact hl.ne')).mul_const
        (truncE K i)).comp_hasFDerivAt l (logitL (truncE K)).hasFDerivAt
    have hrow : tobitH c w l i = (-(truncU w i)) • truncU w +
        (-((truncE K ⬝ᵥ l) ^ 2)⁻¹ * truncE K i) • truncE K := by
      ext j
      simp only [tobitH, h, ↓reduceIte, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, trunc_e_dot]
      ring
    have hh := hq.add hinv
    convert hh using 1
    · funext l'
      simp only [tobitS, h, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, trunc_e_dot]
    · rw [hrow]
      ext h'
      simp only [logitL_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, add_dotProduct,
        smul_dotProduct]
  · have hd : HasDerivAt (fun t : ℝ => -millsUpper t * truncK c w.2 i)
        (-(millsUpper (logitL (truncK c w.2) l) * (millsUpper (logitL (truncK c w.2) l) -
          logitL (truncK c w.2) l)) * truncK c w.2 i) (logitL (truncK c w.2) l) :=
      (mills_hasDerivAt_upper _).neg.mul_const _
    have hh := hd.comp_hasFDerivAt l (logitL (truncK c w.2)).hasFDerivAt
    convert hh using 1
    · funext l'
      simp only [tobitS, h, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
        logitL_apply]
    · ext h'
      simp only [tobitH, h, ↓reduceIte, logitL_apply, _root_.smul_apply, smul_eq_mul,
        Matrix.smul_apply, vecMulVec_apply, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [neg_mul]
      ring

/-- The quadratic form of the Tobit Hessian: for a nonlimit observation
`h'Hh = −(u'h)² − γ⁻²(e'h)²`, for a limit observation `h'Hh = −λ(−v)[λ(−v) + v](k'h)²`. -/
theorem tobit_quad {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l h : Fin (K + 1) → ℝ) :
    h ⬝ᵥ (tobitH c w l *ᵥ h) = if c < w.1 then
      -(truncU w ⬝ᵥ h) ^ 2 - (l (Fin.last K))⁻¹ ^ 2 * (truncE K ⬝ᵥ h) ^ 2
    else -(millsUpper (truncK c w.2 ⬝ᵥ l) * (millsUpper (truncK c w.2 ⬝ᵥ l) -
      truncK c w.2 ⬝ᵥ l)) * (truncK c w.2 ⬝ᵥ h) ^ 2 := by
  unfold tobitH
  split_ifs
  · simp only [sub_mulVec, neg_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sub,
      dotProduct_neg, dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      smul_eq_mul]
    rw [dotProduct_comm h (truncU w), dotProduct_comm h (truncE K)]
    ring
  · simp only [smul_mulVec, vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, smul_eq_mul]
    rw [dotProduct_comm h (truncK c w.2)]
    ring

end Hayashi.MaximumLikelihoodExamples
