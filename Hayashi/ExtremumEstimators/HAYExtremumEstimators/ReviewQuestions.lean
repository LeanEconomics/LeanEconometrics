/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYExtremumEstimators.ProbitNormality
import HAYExtremumEstimators.RegressionNormality
import HAYExtremumEstimators.NLSGMM
import HAYExtremumEstimators.NumericalOptimization
import EMFExtremumEstimators.Trinity
import EMFSamplingDistributions.ChiSquared
import HAYSingleEquationGMM.Asymptotics

/-!
# Review Questions of Hayashi Chapter 7

The Review Questions with provable claims that F6 does not cover (F6 has 7.2.1, 7.2.2, 7.2.5,
7.2.8, 7.3.4–7.3.6, 7.4.6). Several are corollaries of the example modules.

* §7.1: `review_7_1_1` (probit `E(y | x) = Φ(x'θ₀)`, NLS `m`), `review_7_1_2` (probit
  orthogonality `E[x(y − Φ(x'θ₀))] = 0`), `review_7_1_4`, `review_7_1_5`.
* §7.2: `review_7_2_3` (linear NLS identification), `review_7_2_4` (probit NLS identification),
  `review_7_2_6`, `review_7_2_7`.
* §7.3: `review_7_3_1` (`E sₙ(θ₀) = 0`, `−(1/n)E Hₙ(θ₀) = E[sₙsₙ']` for i.i.d. scores),
  `review_7_3_2`, `review_7_3_3` (printed answer corrected).
* §7.4: `review_7_4_2` (the GMM part of (7.4.18), algebra), `review_7_4_3` and `review_7_4_4`
  (without `Σ = −Ψ` the limit is a scaled `χ²`, not `χ²(1)`), `review_7_4_5` (the robust LM
  statistic (7.4.31) is asymptotically `χ²(r)`), `review_7_4_7` (the algebra of (7.4.27) for
  GMM).
* §7.5: `review_7_5_1`, `review_7_5_2`.
-/

namespace Hayashi.ExtremumEstimators

open MeasureTheory Matrix Filter Topology ProbabilityTheory
open Econometrics.SamplingDistributions Econometrics.Asymptotics Hayashi.FiniteSampleOLS
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-! ### §7.1 -/

omit mΩ in
/-- **Hayashi, Review Question 7.1.1** (p. 455): for the probit model `E(y | x) = Φ(x'θ₀)`, so
probit can be estimated by NLS with `m(w; θ) = −(y − Φ(x'θ))²`. -/
theorem review_7_1_1 {p : ℕ} (x θ₀ : Fin p → ℝ) :
    ∑ y : Bool, (y.toNat : ℝ) * probDensity (y, x) θ₀ = normCDF (x ⬝ᵥ θ₀) :=
  prob_condMean x θ₀

/-- **Hayashi, Review Question 7.1.2** (p. 455): in the probit model (`E(y | x) = Φ(x'θ₀)`) the
orthogonality conditions `E[x·(y − Φ(x'θ₀))] = 0` hold (the law of total expectations), so
probit can be estimated by GMM with `g(w; θ) = x·(y − Φ(x'θ))`. -/
theorem review_7_1_2 {p : ℕ} {P : Measure Ω} [IsFiniteMeasure P] {y : Ω → ℝ}
    {x : Ω → Fin p → ℝ} (hx : Measurable x) {θ₀ : Fin p → ℝ} (hy : Integrable y P)
    (hcm : P[y | MeasurableSpace.comap x inferInstance] =ᵐ[P] fun ω => normCDF (x ω ⬝ᵥ θ₀))
    (hxy : ∀ i, Integrable (fun ω => x ω i * y ω) P)
    (hxΦ : ∀ i, Integrable (fun ω => x ω i * normCDF (x ω ⬝ᵥ θ₀)) P) (i : Fin p) :
    ∫ ω, x ω i * (y ω - normCDF (x ω ⬝ᵥ θ₀)) ∂P = 0 := by
  have hm : MeasurableSpace.comap x inferInstance ≤ mΩ := hx.comap_le
  have hxi : StronglyMeasurable[MeasurableSpace.comap x inferInstance] fun ω => x ω i :=
    ((measurable_pi_apply i).comp (comap_measurable x)).stronglyMeasurable
  have h := ebas_integral_mul_condExp (mΩ := mΩ) hm hxi hy (hxy i) hcm
  simp only [mul_sub]
  rw [integral_sub (hxy i) (hxΦ i), h, sub_self]

/-- **Hayashi, Review Question 7.1.4** (pp. 455–456): `E(ε | x) = 0` gives `E[εh(x)] = 0`
(`ngmm_orth_of_condMean`), but `E(εx) = 0` does not give `E(ε | x) = 0`; with `E(εx²) ≠ 0` the
quadratic NLS model is misspecified, `θ₀` does not minimise `E[y − φ(x; θ)]²`, and NLS is not
consistent (`ngmm_rq714`, `ngmm_not_consistent`). -/
theorem review_7_1_4 :
    let x : Fin 3 → ℝ := fun ω => (ω : ℝ) - 1
    let ε : Fin 3 → ℝ := fun ω => x ω ^ 2 - 2 / 3
    (∫ ω, ε ω * x ω ∂ngmmUnif = 0) ∧ (∫ ω, ε ω * x ω ^ 2 ∂ngmmUnif = 2 / 9) ∧
      ¬ (ngmmUnif[ε | MeasurableSpace.comap x inferInstance] =ᵐ[ngmmUnif] fun _ => 0) ∧
      ∫ ω, (ε ω - ngmmQuad (x ω) ![-2 / 3, 0, 1]) ^ 2 ∂ngmmUnif <
        ∫ ω, (ε ω - ngmmQuad (x ω) 0) ^ 2 ∂ngmmUnif :=
  ngmm_rq714

/-- **Hayashi, Review Question 7.1.5** (p. 456): GMM is not invariant to reparameterisation
(`ngmm_not_invariant`). -/
theorem review_7_1_5 :
    let Qn : ℝ → ℝ := fun θ => -(1 / 2) * 1 * (2 - θ * 1) ^ 2
    let Qt : ℝ → ℝ := fun lam => -(1 / 2) * 1 * (1 - lam * 2) ^ 2
    (¬ ∀ θ > 0, Qn θ = Qt (1 / θ)) ∧ ¬ ∀ lam > 0, Qt lam = Qn (1 / lam) :=
  ngmm_not_invariant

/-! ### §7.2 -/

/-- **Hayashi, Review Question 7.2.3** (p. 468): for linear NLS, `φ(x; θ) = x'θ`, conditional
mean identification holds if `E(xx')` is nonsingular: `P{x'θ ≠ x'θ₀} > 0` for `θ ≠ θ₀` (so NLS
identification holds by (7.2.10), F6's `eq_7_2_10`). -/
theorem review_7_2_3 {p : ℕ} {P : Measure Ω} {x : Ω → Fin p → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (hdet : (ebasMxx P x).det ≠ 0) {θ θ₀ : Fin p → ℝ}
    (hne : θ ≠ θ₀) : P {ω | x ω ⬝ᵥ θ ≠ x ω ⬝ᵥ θ₀} ≠ 0 := by
  have h := ebas_measure_ne hx hdet (sub_ne_zero.2 hne)
  simpa only [dotProduct_sub, ne_eq, sub_eq_zero] using h

/-- **Hayashi, Review Question 7.2.4** (p. 469): for probit estimated by NLS
(`φ(x; θ) = Φ(x'θ)`), conditional mean identification holds if `E(xx')` is nonsingular:
`P{Φ(x'θ) ≠ Φ(x'θ₀)} > 0` for `θ ≠ θ₀` (`Φ` strictly increasing). -/
theorem review_7_2_4 {p : ℕ} {P : Measure Ω} {x : Ω → Fin p → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (hdet : (ebasMxx P x).det ≠ 0) {θ θ₀ : Fin p → ℝ}
    (hne : θ ≠ θ₀) : P {ω | normCDF (x ω ⬝ᵥ θ) ≠ normCDF (x ω ⬝ᵥ θ₀)} ≠ 0 := by
  have h := review_7_2_3 hx hdet hne
  refine fun H => h (measure_mono_null (fun ω hω => ?_) H)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact fun he => hω (ncdf_strictMono.injective he)

omit mΩ in
/-- **Hayashi, Review Question 7.2.6** (p. 469): the rank condition is the identification
condition of Proposition 7.7 for linear GMM (`ngmm_rank`). -/
theorem review_7_2_6 {K L : ℕ} (Sxz : Matrix (Fin K) (Fin L) ℝ) (θ₀ : Fin L → ℝ) :
    (∀ θ, θ ≠ θ₀ → Sxz *ᵥ θ₀ - Sxz *ᵥ θ ≠ 0) ↔ Sxz.rank = L :=
  ngmm_rank Sxz θ₀

omit mΩ in
/-- **Hayashi, Review Question 7.2.7** (p. 469): the linear GMM objective is concave for
positive semidefinite `Ŵ`, with Hessian `−S_xz'ŴS_xz` (`ngmm_concave`, `ngmm_hessian`). -/
theorem review_7_2_7 {K L : ℕ} (s : Fin K → ℝ) (S : Matrix (Fin K) (Fin L) ℝ)
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : Wᵀ = W) (hpsd : ∀ u, 0 ≤ u ⬝ᵥ (W *ᵥ u)) :
    ConcaveOn ℝ Set.univ (fun θ => -(1 / 2) * ((s - S *ᵥ θ) ⬝ᵥ (W *ᵥ (s - S *ᵥ θ)))) ∧
      ∀ θ h k : Fin L → ℝ,
        HasDerivAt (fun t : ℝ => (-((-S)ᵀ *ᵥ (W *ᵥ (s + (-S) *ᵥ (θ + t • h))))) ⬝ᵥ k)
          (h ⬝ᵥ ((-(Sᵀ * W * S)) *ᵥ k)) 0 :=
  ⟨ngmm_concave s S hpsd, ngmm_hessian s S hW⟩

/-! ### §7.3 -/

/-- **Hayashi, Review Question 7.3.1** (p. 486): with `sₙ = (1/n)Σ s(w_t; θ₀)` and
`Hₙ = (1/n)Σ H(w_t; θ₀)` for i.i.d. observations (pairwise independent, identically
distributed scores with mean zero and finite second moments) and the information matrix
equality `−E[H(w_t; θ₀)] = E[s s']`: `E[sₙ] = 0` and `−(1/n)E[Hₙ] = E[sₙsₙ']`. -/
theorem review_7_3_1 {p : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {s : ℕ → Ω → Fin p → ℝ} {H : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ}
    (hs2 : ∀ t i, MemLp (fun ω => s t ω i) 2 P) (hs0 : ∀ t i, ∫ ω, s t ω i ∂P = 0)
    (hind : ∀ t u, t ≠ u → IndepFun (s t) (s u) P)
    (hss : ∀ t i j, ∫ ω, s t ω i * s t ω j ∂P = ∫ ω, s 0 ω i * s 0 ω j ∂P)
    (hHi : ∀ t i j, Integrable (fun ω => H t ω i j) P)
    (hH : ∀ t i j, ∫ ω, H t ω i j ∂P = ∫ ω, H 0 ω i j ∂P)
    (hime : ∀ i j, -∫ ω, H 0 ω i j ∂P = ∫ ω, s 0 ω i * s 0 ω j ∂P)
    {n : ℕ} (hn : 0 < n) (i j : Fin p) :
    ∫ ω, (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, s t ω i ∂P = 0 ∧
      -(n : ℝ)⁻¹ * ∫ ω, (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, H t ω i j ∂P =
        ∫ ω, ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, s t ω i) *
          ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, s t ω j) ∂P := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsi : ∀ t i, Integrable (fun ω => s t ω i) P := fun t i => (hs2 t i).integrable one_le_two
  have hcross : ∀ t u, ∫ ω, s t ω i * s u ω j ∂P =
      if t = u then ∫ ω, s 0 ω i * s 0 ω j ∂P else 0 := by
    intro t u
    split_ifs with htu
    · rw [htu]
      exact hss u i j
    · have hi := (hind t u htu).comp (measurable_pi_apply i) (measurable_pi_apply j)
      have h := hi.integral_mul_eq_mul_integral (hsi t i).aestronglyMeasurable
        (hsi u j).aestronglyMeasurable
      simp only [Function.comp_def, Pi.mul_apply] at h
      rw [h, hs0 t i, zero_mul]
  have hprod : ∀ t u, Integrable (fun ω => s t ω i * s u ω j) P := fun t u =>
    (hs2 t i).integrable_mul (hs2 u j)
  refine ⟨?_, ?_⟩
  · rw [integral_const_mul, integral_finsetSum _ fun t _ => hsi t i]
    simp [hs0]
  · have hL : ∫ ω, (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, H t ω i j ∂P = ∫ ω, H 0 ω i j ∂P := by
      rw [integral_const_mul, integral_finsetSum _ fun t _ => hHi t i j]
      simp only [hH, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    have hinner : ∀ t ∈ Finset.range n,
        ∫ ω, ∑ u ∈ Finset.range n, s t ω i * s u ω j ∂P = ∫ ω, s 0 ω i * s 0 ω j ∂P := by
      intro t ht
      rw [integral_finsetSum _ fun u _ => hprod t u, Finset.sum_congr rfl fun u _ => hcross t u,
        Finset.sum_ite_eq]
      simp [Finset.mem_range.1 ht]
    have e : (fun ω => ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, s t ω i) *
        ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, s t ω j)) =
        fun ω => (n : ℝ)⁻¹ * (n : ℝ)⁻¹ *
          ∑ t ∈ Finset.range n, ∑ u ∈ Finset.range n, s t ω i * s u ω j := by
      funext ω
      rw [mul_mul_mul_comm, Finset.sum_mul_sum]
    rw [hL, e, integral_const_mul, integral_finsetSum _ fun t _ =>
      integrable_finsetSum _ fun u _ => hprod t u, Finset.sum_congr rfl hinner]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← hime]
    field_simp

/-- **Hayashi, Review Question 7.3.2** (p. 486): the conditional information matrix equality for
the linear regression model (`rn_cond_ime`). -/
theorem review_7_3_2 {K : ℕ} (x β₀ : Fin K → ℝ) {s2 : ℝ} (hs : 0 < s2) :
    (∀ d, ∫ e, rnScore (x ⬝ᵥ β₀ + e, x) (β₀, s2) d ∂gaussianReal 0 (Real.toNNReal s2) = 0) ∧
      (∀ d d', -∫ e, rnHess (x ⬝ᵥ β₀ + e, x) (β₀, s2) d d' ∂gaussianReal 0 (Real.toNNReal s2) =
        ∫ e, rnScore (x ⬝ᵥ β₀ + e, x) (β₀, s2) d * rnScore (x ⬝ᵥ β₀ + e, x) (β₀, s2) d'
          ∂gaussianReal 0 (Real.toNNReal s2)) ∧
      ∀ d d', ∫ e, rnScore (x ⬝ᵥ β₀ + e, x) (β₀, s2) d * rnScore (x ⬝ᵥ β₀ + e, x) (β₀, s2) d'
          ∂gaussianReal 0 (Real.toNNReal s2) =
        (x ⬝ᵥ d.1) * (x ⬝ᵥ d'.1) / s2 + d.2 * d'.2 / (2 * s2 ^ 2) :=
  rn_cond_ime x β₀ hs

omit mΩ in
/-- **Hayashi, Review Question 7.3.3** (p. 486), corrected: the first estimator (7.3.14) of
`Avar(θ̂)` at the ML estimate is `diag(σ̂²((1/n)Σ x_t x_t')⁻¹, 2σ̂⁴)`, so its `β`-block **is**
`σ̂²((1/n)Σ x_t x_t')⁻¹`; the printed answer "No" is wrong for (7.3.14) (`rn_first_avar`). It is
right for the second estimator (7.3.15) (`rn_opg_ne`). -/
theorem review_7_3_3 {K n : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin K) ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (y : Fin n → ℝ) (hS : 0 < olsResid X y ⬝ᵥ olsResid X y) :
    (-rnHmat X y (olsCoef X y, olsResid X y ⬝ᵥ olsResid X y / n))⁻¹ =
      fromBlocks ((olsResid X y ⬝ᵥ olsResid X y / n) • ((n : ℝ)⁻¹ • (Xᵀ * X))⁻¹) 0 0
        ((2 * (olsResid X y ⬝ᵥ olsResid X y / n) ^ 2) • 1) :=
  (rn_first_avar hn X hX y hS).2

/-! ### §7.4 -/

omit mΩ in
/-- **Hayashi, Review Question 7.4.2** (p. 496), the GMM part of (7.4.18): with
`∂Qₙ(θ)/∂θ = −Gₙ(θ)'Ŵgₙ(θ)` and the mean value expansion `gₙ(θ̃) = gₙ(θ₀) + Gₙ(θ̄)(θ̃ − θ₀)`
(row-wise mean values, F6's `eq_7_3_5`),
`√n ∂Qₙ(θ̃)/∂θ = −Gₙ(θ̃)'Ŵ√n gₙ(θ₀) − Gₙ(θ̃)'ŴGₙ(θ̄)√n(θ̃ − θ₀)`. -/
theorem review_7_4_2 {p K : ℕ} (G Gbar : Matrix (Fin K) (Fin p) ℝ) (W : Matrix (Fin K) (Fin K) ℝ)
    (g0 : Fin K → ℝ) (θt θ₀ : Fin p → ℝ) (c : ℝ) :
    c • (-(Gᵀ *ᵥ (W *ᵥ (g0 + Gbar *ᵥ (θt - θ₀))))) =
      -(Gᵀ *ᵥ (W *ᵥ (c • g0))) - (Gᵀ * W * Gbar) *ᵥ (c • (θt - θ₀)) := by
  simp only [mulVec_add, mulVec_smul, smul_neg, smul_add, ← mulVec_mulVec]
  abel

/-- The scalar trinity limit without `Σ = −Ψ`: if `√n(θ̂ − θ₀) →d N(0, Σ/Ψ²)` (written
`(√Σ/(−Ψ))Z`, `Z ~ N(0, 1)`), the limit of `n(θ̂ − θ₀)²(−Ψ)` is `(Σ/(−Ψ))Z²`, which is
`χ²(1)` if and only if `Σ = −Ψ`. -/
theorem rq_scaled_chisq {psi sig : ℝ} (hpsi : psi < 0) (hsig : 0 < sig) :
    HasLaw (fun z => -psi * (√sig / -psi * z) ^ 2) (chiSq 1) (gaussianReal 0 1) ↔
      sig = -psi := by
  have hp : 0 < -psi := neg_pos.2 hpsi
  have hf : (fun z : ℝ => -psi * (√sig / -psi * z) ^ 2) = fun z => sig / -psi * z ^ 2 := by
    funext z
    rw [mul_pow, div_pow, Real.sq_sqrt hsig.le]
    field_simp
  have hz2 : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := ncdf_setIntegral_eq MeasurableSet.univ fun z : ℝ => z ^ 2
    simp only [Measure.restrict_univ] at h
    rw [h]
    have := (rn_std_moments).2.2.1
    rw [← this]
    congr 1
    funext z
    ring
  rw [hf]
  constructor
  · intro h
    have h1 := h.integral_comp (f := id) aestronglyMeasurable_id
    have h2 := chisq_sq_gaussian.integral_comp (f := id) aestronglyMeasurable_id
    simp only [Function.comp_def, id] at h1 h2
    rw [integral_const_mul, hz2, mul_one] at h1
    rw [hz2] at h2
    rw [← h2] at h1
    have hpne : psi ≠ 0 := hpsi.ne
    field_simp at h1
    linarith
  · intro h
    rw [h, div_self hp.ne']
    simpa using chisq_sq_gaussian

/-- **Hayashi, Review Question 7.4.3** (p. 496): the LR statistic is not asymptotically `χ²`
without `Σ = −Ψ`: in the scalar case its limit `(Σ/(−Ψ))Z²` (from (7.4.27)) has law `χ²(1)` if
and only if `Σ = −Ψ` (`rq_scaled_chisq`). -/
theorem review_7_4_3 {psi sig : ℝ} (hpsi : psi < 0) (hsig : 0 < sig) :
    HasLaw (fun z => -psi * (√sig / -psi * z) ^ 2) (chiSq 1) (gaussianReal 0 1) ↔
      sig = -psi :=
  rq_scaled_chisq hpsi hsig

/-- **Hayashi, Review Question 7.4.4** (p. 496): with serially correlated `w_t`, the statistics
of Table 7.2 estimate `Avar` by `E[s s'] = −Ψ` while `√n(θ̂ − θ₀)` has the long-run variance
`Σ ≠ E[s s']` in its sandwich; in the scalar case each statistic's limit is `(Σ/(−Ψ))Z²`, which
is `χ²(1)` only if `Σ = −Ψ`: none of the three is asymptotically `χ²` in general. -/
theorem review_7_4_4 {psi sig : ℝ} (hpsi : psi < 0) (hsig : 0 < sig) (hne : sig ≠ -psi) :
    ¬ HasLaw (fun z => -psi * (√sig / -psi * z) ^ 2) (chiSq 1) (gaussianReal 0 1) :=
  fun h => hne ((rq_scaled_chisq hpsi hsig).1 h)

omit mΩ in
/-- **Hayashi, Review Question 7.4.5** (p. 496), the algebra of (7.4.31): with the Lagrange
first-order condition `∂Qₙ(θ̃)/∂θ = −Ã'γₙ`, the robust LM statistic
`n(∂Qₙ/∂θ)'Ψ̃⁻¹Ã'[ÃΨ̃⁻¹Σ̃Ψ̃⁻¹Ã']⁻¹ÃΨ̃⁻¹(∂Qₙ/∂θ)` equals `(√nγₙ)'B̃M̃⁻¹B̃(√nγₙ)` with
`B̃ = ÃΨ̃⁻¹Ã'`, `M̃ = ÃΨ̃⁻¹Σ̃Ψ̃⁻¹Ã'`. -/
theorem review_7_4_5_alg {p r : ℕ} (A : Matrix (Fin r) (Fin p) ℝ)
    (Psi Sig : Matrix (Fin p) (Fin p) ℝ) (γ : Fin r → ℝ) (n : ℝ) (hn : 0 ≤ n) :
    n * ((-(Aᵀ *ᵥ γ)) ⬝ᵥ ((Psi⁻¹ * Aᵀ * (A * Psi⁻¹ * Sig * Psi⁻¹ * Aᵀ)⁻¹ * A * Psi⁻¹) *ᵥ
        (-(Aᵀ *ᵥ γ)))) =
      (√n • γ) ⬝ᵥ (((A * Psi⁻¹ * Aᵀ) * (A * Psi⁻¹ * Sig * Psi⁻¹ * Aᵀ)⁻¹ * (A * Psi⁻¹ * Aᵀ)) *ᵥ
        (√n • γ)) := by
  set M := (A * Psi⁻¹ * Sig * Psi⁻¹ * Aᵀ)⁻¹
  have e1 : (-(Aᵀ *ᵥ γ)) ⬝ᵥ ((Psi⁻¹ * Aᵀ * M * A * Psi⁻¹) *ᵥ (-(Aᵀ *ᵥ γ))) =
      γ ⬝ᵥ (((A * Psi⁻¹ * Aᵀ) * M * (A * Psi⁻¹ * Aᵀ)) *ᵥ γ) := by
    rw [neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg, nopt_transpose, dotProduct_comm]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [e1, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.mul_self_sqrt hn]

omit mΩ in
/-- Hayashi, Review Question 7.4.5: `Avar(√nγₙ) = B⁻¹MB⁻¹` (the first equality in (7.4.23),
valid without `Σ = −Ψ`) has inverse `BM⁻¹B`, `B = AΨ⁻¹A'`, `M = AΨ⁻¹ΣΨ⁻¹A'`. -/
theorem review_7_4_5_inv {r : ℕ} {B M : Matrix (Fin r) (Fin r) ℝ} (hB : B.det ≠ 0)
    (hM : M.det ≠ 0) : (B⁻¹ * M * B⁻¹)⁻¹ = B * M⁻¹ * B := by
  refine Matrix.inv_eq_right_inv ?_
  have hBu := isUnit_iff_ne_zero.2 hB
  have hMu := isUnit_iff_ne_zero.2 hM
  calc B⁻¹ * M * B⁻¹ * (B * M⁻¹ * B) = B⁻¹ * M * (B⁻¹ * B) * M⁻¹ * B := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [nonsing_inv_mul _ hBu, Matrix.mul_one, Matrix.mul_assoc B⁻¹,
          mul_nonsing_inv _ hMu, Matrix.mul_one, nonsing_inv_mul _ hBu]

/-- **Hayashi, Review Question 7.4.5** (p. 496): the robust LM statistic (7.4.31) is
asymptotically `χ²(r)` without `Σ = −Ψ`: if `√nγₙ →d N(0, V)` with `V = B⁻¹MB⁻¹` positive
definite (the first equality in (7.4.23)) and `Ã, Ψ̃, Σ̃ →p A, Ψ, Σ`, then
`LM = (√nγₙ)'B̃M̃⁻¹B̃(√nγₙ) →d Z'V⁻¹Z ~ χ²(r)`. -/
theorem review_7_4_5 {Ω' : Type*} [MeasurableSpace Ω'] {p r : ℕ} (hr : 0 < r) {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d : ℕ → Ω → EuclideanSpace ℝ (Fin r)} {Z : Ω' → EuclideanSpace ℝ (Fin r)}
    {A : Matrix (Fin r) (Fin p) ℝ} {Psi Sig : Matrix (Fin p) (Fin p) ℝ}
    (hPsi : Psi.det ≠ 0) (hB : (A * Psi⁻¹ * Aᵀ).det ≠ 0)
    (hM : (A * Psi⁻¹ * Sig * Psi⁻¹ * Aᵀ).det ≠ 0)
    (hV : ((A * Psi⁻¹ * Aᵀ)⁻¹ * (A * Psi⁻¹ * Sig * Psi⁻¹ * Aᵀ) * (A * Psi⁻¹ * Aᵀ)⁻¹).PosDef)
    (hd : TendstoInDistribution d atTop Z (fun _ => P) P')
    (hZ : HasLaw Z (multivariateGaussian 0
      ((A * Psi⁻¹ * Aᵀ)⁻¹ * (A * Psi⁻¹ * Sig * Psi⁻¹ * Aᵀ) * (A * Psi⁻¹ * Aᵀ)⁻¹)) P')
    {At : ℕ → Ω → Matrix (Fin r) (Fin p) ℝ} {Psit Sigt : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ}
    (hA : PlimMat P At A) (hPs : PlimMat P Psit Psi) (hSg : PlimMat P Sigt Sig)
    (hm : ∀ n, AEMeasurable (fun ω => inner ℝ (d n ω)
      (mulVecE ((At n ω * (Psit n ω)⁻¹ * (At n ω)ᵀ) *
        (At n ω * (Psit n ω)⁻¹ * Sigt n ω * (Psit n ω)⁻¹ * (At n ω)ᵀ)⁻¹ *
        (At n ω * (Psit n ω)⁻¹ * (At n ω)ᵀ)) (d n ω))) P) :
    TendstoInDistribution (fun n ω => inner ℝ (d n ω)
      (mulVecE ((At n ω * (Psit n ω)⁻¹ * (At n ω)ᵀ) *
        (At n ω * (Psit n ω)⁻¹ * Sigt n ω * (Psit n ω)⁻¹ * (At n ω)ᵀ)⁻¹ *
        (At n ω * (Psit n ω)⁻¹ * (At n ω)ᵀ)) (d n ω))) atTop
      (fun ω => inner ℝ (Z ω) (mulVecE ((A * Psi⁻¹ * Aᵀ)⁻¹ *
        (A * Psi⁻¹ * Sig * Psi⁻¹ * Aᵀ) * (A * Psi⁻¹ * Aᵀ)⁻¹)⁻¹ (Z ω))) (fun _ => P) P' ∧
      HasLaw (fun ω => inner ℝ (Z ω) (mulVecE ((A * Psi⁻¹ * Aᵀ)⁻¹ *
        (A * Psi⁻¹ * Sig * Psi⁻¹ * Aᵀ) * (A * Psi⁻¹ * Aᵀ)⁻¹)⁻¹ (Z ω))) (chiSq r) P' := by
  set B := A * Psi⁻¹ * Aᵀ
  set M := A * Psi⁻¹ * Sig * Psi⁻¹ * Aᵀ
  have hPi := cmt_plimMat_inv hPs hPsi
  have hAt := Hayashi.SingleEquationGMM.gasy_plimMat_transpose hA
  have hBt : PlimMat P (fun n ω => At n ω * (Psit n ω)⁻¹ * (At n ω)ᵀ) B :=
    cmt_plimMat_mul (cmt_plimMat_mul hA hPi) hAt
  have hMt : PlimMat P (fun n ω => At n ω * (Psit n ω)⁻¹ * Sigt n ω * (Psit n ω)⁻¹ * (At n ω)ᵀ)
      M := cmt_plimMat_mul (cmt_plimMat_mul (cmt_plimMat_mul (cmt_plimMat_mul hA hPi) hSg) hPi)
        hAt
  have hW : PlimMat P (fun n ω => (At n ω * (Psit n ω)⁻¹ * (At n ω)ᵀ) *
      (At n ω * (Psit n ω)⁻¹ * Sigt n ω * (Psit n ω)⁻¹ * (At n ω)ᵀ)⁻¹ *
      (At n ω * (Psit n ω)⁻¹ * (At n ω)ᵀ)) (B⁻¹ * M * B⁻¹)⁻¹ := by
    rw [review_7_4_5_inv hB hM]
    exact cmt_plimMat_mul (cmt_plimMat_mul hBt (cmt_plimMat_inv hMt hM)) hBt
  refine ⟨slutsky_quadForm hd hW hm, ?_⟩
  have h := Econometrics.ExtremumEstimators.trin_chisq hr hV.posSemidef hZ 1
    (by simpa using hV)
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp [mulVecE]

omit mΩ in
/-- **Hayashi, Review Question 7.4.7** (p. 497), the algebra of (7.4.27) for GMM: with
`Qₙ(θ) = −½gₙ(θ)'Ŵgₙ(θ)` (symmetric `Ŵ`), the expansion (7.4.33)
`gₙ(θ̃) = gₙ(θ̂) + Gₙ(θ̂)(θ̃ − θ̂) + ρₙ` and the first-order condition `Gₙ(θ̂)'Ŵgₙ(θ̂) = 0`,
`2n[Qₙ(θ̂) − Qₙ(θ̃)] = n(θ̃ − θ̂)'G'ŴG(θ̃ − θ̂) + n[2gₙ(θ̂)'Ŵρₙ + 2(GΔ)'Ŵρₙ + ρₙ'Ŵρₙ]`,
`Δ = θ̃ − θ̂`, exactly (the cross term `gₙ(θ̂)'ŴGΔ` vanishes by the first-order condition). The
remaining `o_p` step (the bracket vanishes when `√nρₙ →p 0`) is not formalised. -/
theorem review_7_4_7 {p K : ℕ} (g : Fin K → ℝ) (G : Matrix (Fin K) (Fin p) ℝ)
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : Wᵀ = W) (hfoc : Gᵀ *ᵥ (W *ᵥ g) = 0)
    (Δ : Fin p → ℝ) (ρ : Fin K → ℝ) (n : ℝ) :
    2 * n * (-(1 / 2) * (g ⬝ᵥ (W *ᵥ g)) -
        -(1 / 2) * ((g + G *ᵥ Δ + ρ) ⬝ᵥ (W *ᵥ (g + G *ᵥ Δ + ρ)))) =
      n * (Δ ⬝ᵥ ((Gᵀ * W * G) *ᵥ Δ)) +
        n * (2 * (g ⬝ᵥ (W *ᵥ ρ)) + 2 * ((G *ᵥ Δ) ⬝ᵥ (W *ᵥ ρ)) + ρ ⬝ᵥ (W *ᵥ ρ)) := by
  have hcross : (G *ᵥ Δ) ⬝ᵥ (W *ᵥ g) = 0 := by
    rw [← nopt_transpose, hfoc, zero_dotProduct]
  have hq : Δ ⬝ᵥ ((Gᵀ * W * G) *ᵥ Δ) = (G *ᵥ Δ) ⬝ᵥ (W *ᵥ (G *ᵥ Δ)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm, nopt_transpose, dotProduct_comm]
  rw [hq]
  simp only [mulVec_add, dotProduct_add, add_dotProduct, nopt_symm hW g (G *ᵥ Δ),
    nopt_symm hW g ρ, nopt_symm hW (G *ᵥ Δ) ρ, hcross]
  ring

/-! ### §7.5 -/

/-- **Hayashi, Review Question 7.5.1** (p. 500): if `Qₙ` is concave, the Newton–Raphson step
does not decrease the quadratic approximation: with `H` symmetric, nonsingular and equal to the
second derivative of `Qₙ` along every line through `θ̂_j`,
`Qₙ(θ̂_j) + s'Δ + ½Δ'HΔ − Qₙ(θ̂_j) = −½Δ'HΔ ≥ 0` (`nopt_nr_gain`, `nopt_concave_nsd`). -/
theorem review_7_5_1 {p : ℕ} {Qn : (Fin p → ℝ) → ℝ} (hc : ConcaveOn ℝ Set.univ Qn)
    (θj : Fin p → ℝ) (s : Fin p → ℝ) {H : Matrix (Fin p) (Fin p) ℝ} (hdet : H.det ≠ 0)
    (hd : ∀ v, Differentiable ℝ fun t : ℝ => Qn (θj + t • v))
    (h2 : ∀ v, HasDerivAt (deriv fun t : ℝ => Qn (θj + t • v)) (v ⬝ᵥ (H *ᵥ v)) 0) :
    Qn θj ≤ noptQuad (Qn θj) s H θj (noptNR s H θj) := by
  have hg := nopt_nr_gain (Qn θj) s hdet θj
  have := nopt_concave_nsd hc θj (noptNR s H θj - θj) (hd _) (h2 _)
  linarith

/-- **Hayashi, Review Question 7.5.2** ((7.5.12), p. 500): Gauss–Newton for NLS
(`nopt_gn_nls`). -/
theorem review_7_5_2 {p n : ℕ} (hn : 0 < n) (D : Matrix (Fin n) (Fin p) ℝ)
    (hD : (Dᵀ * D).det ≠ 0) (r : Fin n → ℝ) (θj : Fin p → ℝ) :
    IsMaxOn (fun θ => -(n : ℝ)⁻¹ * ((r - D *ᵥ (θ - θj)) ⬝ᵥ (r - D *ᵥ (θ - θj)))) Set.univ
        (θj + ((n : ℝ)⁻¹ • (Dᵀ * D))⁻¹ *ᵥ ((n : ℝ)⁻¹ • (Dᵀ *ᵥ r))) ∧
      θj + ((n : ℝ)⁻¹ • (Dᵀ * D))⁻¹ *ᵥ ((n : ℝ)⁻¹ • (Dᵀ *ᵥ r)) = θj + olsCoef D r :=
  nopt_gn_nls hn D hD r θj

end Hayashi.ExtremumEstimators
